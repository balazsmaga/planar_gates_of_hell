import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-!
# Indexing a list of paired cumulative functions by matrix rows

This file is completely generic in both entries of each pair. In particular,
it does not assume a permutation or any discrepancy bound.
-/

namespace Planar

/-- A list of length `n` can be written as `List.ofFn` over `Fin n`. -/
theorem exists_ofFn_of_length_eq {α : Type*} {n : ℕ}
    (xs : List α) (hlen : xs.length = n) :
    ∃ f : Fin n → α, xs = List.ofFn f := by
  subst n
  exact ⟨xs.get, (List.ofFn_get xs).symm⟩

/-- If the first entries of a list of pairs are a prescribed indexed list,
its second entries can be indexed compatibly, preserving the exact pair list. -/
theorem exists_ofFn_pairs {α β : Type*} {n : ℕ}
    (zs : List (α × β)) (a : Fin n → α)
    (hmap : zs.map Prod.fst = List.ofFn a) :
    ∃ b : Fin n → β, zs = List.ofFn (fun i => (a i, b i)) := by
  have hlen : zs.length = n := by
    have h := congrArg List.length hmap
    simpa only [List.length_map, List.length_ofFn] using h
  obtain ⟨f, hf⟩ := exists_ofFn_of_length_eq zs hlen
  rw [hf] at hmap ⊢
  have hfst : (fun i => (f i).1) = a := by
    apply List.ofFn_injective
    simpa only [List.map_ofFn, Function.comp_def] using hmap
  refine ⟨fun i => (f i).2, ?_⟩
  apply congrArg List.ofFn
  funext i
  apply Prod.ext
  · exact congrFun hfst i
  · rfl

/-- A useful exact identity after obtaining the paired `ofFn` representation. -/
theorem map_ofFn_pairs {α β γ : Type*} {n : ℕ}
    {zs : List (α × β)} {a : Fin n → α} {b : Fin n → β}
    (hzs : zs = List.ofFn (fun i => (a i, b i))) (F : α × β → γ) :
    zs.map F = List.ofFn (fun i => F (a i, b i)) := by
  rw [hzs, List.map_ofFn]
  rfl

/-- The corresponding finite-sum identity, for either natural or real errors. -/
theorem sum_map_ofFn_pairs {α β γ : Type*} [AddCommMonoid γ] {n : ℕ}
    {zs : List (α × β)} {a : Fin n → α} {b : Fin n → β}
    (hzs : zs = List.ofFn (fun i => (a i, b i))) (F : α × β → γ) :
    (zs.map F).sum = ∑ i : Fin n, F (a i, b i) := by
  rw [map_ofFn_pairs hzs, List.sum_ofFn]

end Planar
