import Planar.QuantileSplit
import Planar.TreeCorridor

/-!
# Constructing rounded cumulative rows

The recursive construction is existential but fully proved.  Its input is an
ordered list of real cumulative rows of mass one and an integer cumulative
row of the same total mass.  Its output consists of integer cumulative rows
of mass one, preserving the parent counts at every cut.  The error lists
satisfy the simultaneous prefix corridor invariant.
-/

noncomputable section

namespace Planar

abbrev Cut (N : ℕ) := Fin (N + 1)
abbrev RealCDF (N : ℕ) := Cut N → ℝ
abbrev NatCDF (N : ℕ) := Cut N → ℕ

def IsUnitCDF {N : ℕ} (f : RealCDF N) : Prop :=
  Monotone f ∧ f 0 = 0 ∧ f (Fin.last N) = 1

def IsNatCDF {N : ℕ} (f : NatCDF N) (m : ℕ) : Prop :=
  Monotone f ∧ f 0 = 0 ∧ f (Fin.last N) = m

def realCDFSum {N : ℕ} (fs : List (RealCDF N)) (j : Cut N) : ℝ :=
  (fs.map (fun f => f j)).sum

def natCDFSum {N : ℕ} (fs : List (NatCDF N)) (j : Cut N) : ℕ :=
  (fs.map (fun f => f j)).sum

def rowErrors {N : ℕ} (zs : List (RealCDF N × NatCDF N)) (j : Cut N) : List ℝ :=
  zs.map (fun z => (z.2 j : ℝ) - z.1 j)

@[simp] theorem realCDFSum_nil {N : ℕ} (j : Cut N) : realCDFSum [] j = 0 := rfl

@[simp] theorem realCDFSum_cons {N : ℕ} (f : RealCDF N)
    (fs : List (RealCDF N)) (j : Cut N) :
    realCDFSum (f :: fs) j = f j + realCDFSum fs j := by
  simp [realCDFSum]

@[simp] theorem realCDFSum_append {N : ℕ} (fs gs : List (RealCDF N)) (j : Cut N) :
    realCDFSum (fs ++ gs) j = realCDFSum fs j + realCDFSum gs j := by
  simp [realCDFSum]

theorem realCDFSum_mono {N : ℕ} (fs : List (RealCDF N))
    (hf : ∀ f ∈ fs, Monotone f) : Monotone (realCDFSum fs) := by
  intro i j hij
  induction fs with
  | nil => simp
  | cons f fs ih =>
      simp only [realCDFSum_cons]
      exact add_le_add (hf f (by simp) hij)
        (ih (fun g hg => hf g (by simp [hg])))

theorem realCDFSum_zero {N : ℕ} (fs : List (RealCDF N))
    (hf : ∀ f ∈ fs, f 0 = 0) : realCDFSum fs 0 = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      rw [realCDFSum_cons, hf f (by simp),
        ih (fun g hg => hf g (by simp [hg]))]
      simp

theorem realCDFSum_last {N : ℕ} (fs : List (RealCDF N))
    (hf : ∀ f ∈ fs, f (Fin.last N) = 1) :
    realCDFSum fs (Fin.last N) = (fs.length : ℝ) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      rw [realCDFSum_cons, hf f (by simp),
        ih (fun g hg => hf g (by simp [hg]))]
      simp [add_comm]

@[simp] theorem rowErrors_append {N : ℕ}
    (xs ys : List (RealCDF N × NatCDF N)) (j : Cut N) :
    rowErrors (xs ++ ys) j = rowErrors xs j ++ rowErrors ys j := by
  simp [rowErrors]

theorem rowErrors_sum {N : ℕ} (zs : List (RealCDF N × NatCDF N)) (j : Cut N) :
    (rowErrors zs j).sum =
      (natCDFSum (zs.map Prod.snd) j : ℝ) - realCDFSum (zs.map Prod.fst) j := by
  induction zs with
  | nil => simp [rowErrors, natCDFSum, realCDFSum]
  | cons z zs ih =>
      simp only [rowErrors, List.map_cons, List.sum_cons] at ih ⊢
      simp only [natCDFSum, realCDFSum, List.map_cons, List.sum_cons, Nat.cast_add]
      simp only [rowErrors, natCDFSum, realCDFSum] at ih
      linarith

/-- The numerical corridor for a split gives its local absolute-variation budget. -/
theorem split_variation_budget {a e : ℝ}
    (hlo : min 0 e - 1 / 2 ≤ a)
    (hhi : a ≤ max 0 e + 1 / 2) :
    |a| + |e - a| ≤ |e| + 1 := by
  rcases le_total 0 e with he | he
  · simp only [min_eq_left he, max_eq_right he] at hlo hhi
    rw [abs_of_nonneg he]
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
      rcases le_total 0 (e-a) with hea | hea
      · rw [abs_of_nonneg hea]; linarith
      · rw [abs_of_nonpos hea]; linarith
    · rw [abs_of_nonpos ha, abs_of_nonneg (by linarith : 0 ≤ e-a)]
      linarith
  · simp only [min_eq_right he, max_eq_left he] at hlo hhi
    rw [abs_of_nonpos he]
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha, abs_of_nonpos (by linarith : e-a ≤ 0)]
      linarith
    · rw [abs_of_nonpos ha]
      rcases le_total 0 (e-a) with hea | hea
      · rw [abs_of_nonneg hea]; linarith
      · rw [abs_of_nonpos hea]; linarith

/-- Exact output contract for the recursive construction. -/
def RoundedCDFRows {N : ℕ} (fs : List (RealCDF N)) (b : NatCDF N)
    (H : ℕ) (zs : List (RealCDF N × NatCDF N)) : Prop :=
  zs.map Prod.fst = fs ∧
  (∀ z ∈ zs, IsNatCDF z.2 1) ∧
  (∀ j, natCDFSum (zs.map Prod.snd) j = b j) ∧
  (∀ j, ListPrefixBudget (rowErrors zs j) H)

/-- Simultaneous rounding of all column cuts, by induction on the row-tree height. -/
theorem cumulative_rounding (N H : ℕ) (fs : List (RealCDF N))
    (hf : ∀ f ∈ fs, IsUnitCDF f) (hlen : fs.length ≤ 2 ^ H)
    (b : NatCDF N) (hb : IsNatCDF b fs.length) :
    ∃ zs, RoundedCDFRows fs b H zs := by
  induction H generalizing fs b with
  | zero =>
      simp only [pow_zero] at hlen
      cases fs with
      | nil =>
          have hbzero (j : Cut N) : b j = 0 := by
            have hx := hb.1 (Fin.le_last j)
            have he : b (Fin.last N) = 0 := hb.2.2
            omega
          refine ⟨[], rfl, ?_, ?_, ?_⟩
          · simp
          · intro j; simp [natCDFSum, hbzero]
          · intro j; exact listPrefixBudget_nil
      | cons f fs =>
          have hfs : fs = [] := by
            have hz : fs.length = 0 := by simp only [List.length_cons] at hlen; omega
            exact List.length_eq_zero_iff.mp hz
          subst fs
          refine ⟨[(f,b)], rfl, ?_, ?_, ?_⟩
          · intro z hz
            have hz' : z = (f,b) := by simpa using hz
            subst z
            simpa using hb
          · intro j; simp [natCDFSum]
          · intro j; exact listPrefixBudget_singleton _
  | succ H ih =>
      let m := fs.length
      let ell := m / 2
      let ls := fs.take ell
      let rs := fs.drop ell
      have hparts : ls ++ rs = fs := List.take_append_drop ell fs
      have hllen : ls.length = ell := by
        simp only [ls, List.length_take]
        exact min_eq_left (Nat.div_le_self m 2)
      have hrlen : rs.length = m - ell := by simp [rs, m]
      have hell : ell ≤ m := Nat.div_le_self m 2
      have hllen_bound : ls.length ≤ 2 ^ H := by
        rw [hllen]
        have hh : m ≤ 2 ^ H * 2 := by simpa only [m, pow_succ] using hlen
        dsimp [ell]; omega
      have hrlen_bound : rs.length ≤ 2 ^ H := by
        rw [hrlen]
        have hh : m ≤ 2 ^ H * 2 := by simpa only [m, pow_succ] using hlen
        dsimp [ell]; omega
      have hlf : ∀ f ∈ ls, IsUnitCDF f := by
        intro f hmem
        apply hf f
        rw [← hparts]
        exact List.mem_append_left _ hmem
      have hrf : ∀ f ∈ rs, IsUnitCDF f := by
        intro f hmem
        apply hf f
        rw [← hparts]
        exact List.mem_append_right _ hmem
      let C := realCDFSum fs
      let L := realCDFSum ls
      let R := realCDFSum rs
      have hCLR (j : Cut N) : C j = L j + R j := by
        dsimp [C, L, R]
        rw [← hparts, realCDFSum_append]
      have hC0 : C 0 = 0 := realCDFSum_zero fs (fun f h => (hf f h).2.1)
      have hL0 : L 0 = 0 := realCDFSum_zero ls (fun f h => (hlf f h).2.1)
      have hCm : C (Fin.last N) = (m : ℝ) :=
        realCDFSum_last fs (fun f h => (hf f h).2.2)
      have hLell : L (Fin.last N) = (ell : ℝ) := by
        have hh := realCDFSum_last ls (fun f h => (hlf f h).2.2)
        simpa only [hllen] using hh
      have hLmono : Monotone L := realCDFSum_mono ls (fun f h => (hlf f h).1)
      have hRmono : Monotone R := realCDFSum_mono rs (fun f h => (hrf f h).1)
      have hordered : ∀ i j, i ≤ j → 0 ≤ L j - L i ∧ L j - L i ≤ C j - C i := by
        intro i j hij
        have hl := hLmono hij
        have hr := hRmono hij
        rw [hCLR j, hCLR i]
        constructor <;> linarith
      obtain ⟨q, hq0, hqm, hqmono, hqbound, hqlip, hqerr⟩ :=
        quantile_split_exists_nat N m ell C L hC0 hL0 hCm hLell hordered
      let bl : NatCDF N := fun j => q (b j)
      let br : NatCDF N := fun j => b j - q (b j)
      have hb0 : b 0 = 0 := hb.2.1
      have hbm : b (Fin.last N) = m := hb.2.2
      have hbl : IsNatCDF bl ls.length := by
        refine ⟨hqmono.comp hb.1, ?_, ?_⟩
        · simp [bl, hb0, hq0]
        · simp [bl, hbm, hqm, hllen]
      have hbr : IsNatCDF br rs.length := by
        refine ⟨(nat_complement_mono q hqbound hqlip).comp hb.1, ?_, ?_⟩
        · simp [br, hb0, hq0]
        · simp [br, hbm, hqm, hrlen]
      have hsum_b (j : Cut N) : bl j + br j = b j := by
        dsimp [bl, br]
        exact Nat.add_sub_of_le (hqbound (b j))
      obtain ⟨zl, hzlmap, hzlunit, hzlsum, hzlbudget⟩ := ih ls hlf hllen_bound bl hbl
      obtain ⟨zr, hzrmap, hzrunit, hzrsum, hzrbudget⟩ := ih rs hrf hrlen_bound br hbr
      refine ⟨zl ++ zr, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_append, hzlmap, hzrmap, hparts]
      · intro z hz
        rcases List.mem_append.mp hz with hl | hr
        · exact hzlunit z hl
        · exact hzrunit z hr
      · intro j
        simpa only [natCDFSum, List.map_append, List.sum_append] using
          (show natCDFSum (zl.map Prod.snd) j + natCDFSum (zr.map Prod.snd) j = b j by
            rw [hzlsum, hzrsum, hsum_b])
      · intro j
        rw [rowErrors_append]
        apply listPrefixBudget_append (hzlbudget j) (hzrbudget j)
        have hleft : (rowErrors zl j).sum = (bl j : ℝ) - L j := by
          rw [rowErrors_sum, hzlmap, hzlsum]
        have hright : (rowErrors zr j).sum = (br j : ℝ) - R j := by
          rw [rowErrors_sum, hzrmap, hzrsum]
        have hcast : (bl j : ℝ) + (br j : ℝ) = (b j : ℝ) := by
          exact_mod_cast hsum_b j
        have he : (br j : ℝ) - R j = ((b j : ℝ) - C j) - ((bl j : ℝ) - L j) := by
          rw [hCLR j]; linarith
        have hbounds := hqerr j (b j)
        have hv := split_variation_budget hbounds.1 hbounds.2
        change |(bl j : ℝ) - L j| + |((b j : ℝ) - C j) - ((bl j : ℝ) - L j)| ≤
          |(b j : ℝ) - C j| + 1 at hv
        rw [hleft, hright, he]
        have hcancel : ((bl j : ℝ) - L j) +
            (((b j : ℝ) - C j) - ((bl j : ℝ) - L j)) = (b j : ℝ) - C j := by
          ring
        rw [hcancel]
        exact hv

end Planar
