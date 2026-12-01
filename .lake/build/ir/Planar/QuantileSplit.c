// Lean compiler output
// Module: Planar.QuantileSplit
// Imports: Init Mathlib.Data.Real.Archimedean Mathlib.Algebra.Order.Floor.Ring Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Fintype.Basic Mathlib.Data.Fin.Basic Mathlib.Order.Fin.Basic Lean.Elab.Tactic.Omega Lean.Elab.Tactic.NormCast
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* l_Finset_fold___rarg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Mathlib_Data_Real_Basic_0__Real_zero;
extern lean_object* l_Real_lattice;
lean_object* l_WithTop_some___rarg(lean_object*);
LEAN_EXPORT lean_object* l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1(lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_3258_(lean_object*, lean_object*);
lean_object* l_Lattice_toSemilatticeInf___elambda__1___rarg(lean_object*, lean_object*, lean_object*);
static lean_object* l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1___rarg___closed__1;
LEAN_EXPORT lean_object* l_Finset_inf___at_Planar_quantilePrimitive___spec__2(lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_579_(lean_object*);
lean_object* l_WithTop_untop___rarg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_quantilePrimitive___rarg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_quantilePrimitive___rarg___lambda__1(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg___closed__1;
lean_object* l_Function_comp___rarg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1___rarg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_quantilePrimitive(lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg___lambda__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg___lambda__1(lean_object* x_1, lean_object* x_2) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
if (lean_obj_tag(x_2) == 0)
{
lean_object* x_3; 
x_3 = lean_box(0);
return x_3;
}
else
{
uint8_t x_4; 
x_4 = !lean_is_exclusive(x_2);
if (x_4 == 0)
{
return x_2;
}
else
{
lean_object* x_5; lean_object* x_6; 
x_5 = lean_ctor_get(x_2, 0);
lean_inc(x_5);
lean_dec(x_2);
x_6 = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(x_6, 0, x_5);
return x_6;
}
}
}
else
{
if (lean_obj_tag(x_2) == 0)
{
uint8_t x_7; 
x_7 = !lean_is_exclusive(x_1);
if (x_7 == 0)
{
return x_1;
}
else
{
lean_object* x_8; lean_object* x_9; 
x_8 = lean_ctor_get(x_1, 0);
lean_inc(x_8);
lean_dec(x_1);
x_9 = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(x_9, 0, x_8);
return x_9;
}
}
else
{
lean_object* x_10; uint8_t x_11; 
x_10 = lean_ctor_get(x_1, 0);
lean_inc(x_10);
lean_dec(x_1);
x_11 = !lean_is_exclusive(x_2);
if (x_11 == 0)
{
lean_object* x_12; lean_object* x_13; lean_object* x_14; 
x_12 = lean_ctor_get(x_2, 0);
x_13 = l_Real_lattice;
x_14 = l_Lattice_toSemilatticeInf___elambda__1___rarg(x_13, x_10, x_12);
lean_ctor_set(x_2, 0, x_14);
return x_2;
}
else
{
lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; 
x_15 = lean_ctor_get(x_2, 0);
lean_inc(x_15);
lean_dec(x_2);
x_16 = l_Real_lattice;
x_17 = l_Lattice_toSemilatticeInf___elambda__1___rarg(x_16, x_10, x_15);
x_18 = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(x_18, 0, x_17);
return x_18;
}
}
}
}
}
static lean_object* _init_l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg___lambda__1), 2, 0);
return x_1;
}
}
LEAN_EXPORT lean_object* l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; 
x_3 = lean_box(0);
x_4 = l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg___closed__1;
x_5 = l_Finset_fold___rarg(x_4, lean_box(0), lean_box(0), x_3, x_2, x_1);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Finset_inf___at_Planar_quantilePrimitive___spec__2(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_alloc_closure((void*)(l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg), 2, 0);
return x_2;
}
}
static lean_object* _init_l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1___rarg___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_WithTop_some___rarg), 1, 0);
return x_1;
}
}
LEAN_EXPORT lean_object* l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1___rarg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_4 = l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1___rarg___closed__1;
x_5 = lean_alloc_closure((void*)(l_Function_comp___rarg), 3, 2);
lean_closure_set(x_5, 0, x_4);
lean_closure_set(x_5, 1, x_3);
x_6 = l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg(x_1, x_5);
x_7 = l_WithTop_untop___rarg(x_6, lean_box(0));
lean_dec(x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_alloc_closure((void*)(l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1___rarg), 3, 0);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Planar_quantilePrimitive___rarg___lambda__1(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; 
lean_inc(x_4);
x_5 = lean_apply_1(x_1, x_4);
x_6 = lean_apply_1(x_2, x_4);
x_7 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_579_(x_6);
x_8 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_3, x_7);
x_9 = l___private_Mathlib_Data_Real_Basic_0__Real_zero;
x_10 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_3258_(x_9, x_8);
x_11 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_5, x_10);
return x_11;
}
}
LEAN_EXPORT lean_object* l_Planar_quantilePrimitive___rarg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; 
x_6 = lean_alloc_closure((void*)(l_Planar_quantilePrimitive___rarg___lambda__1), 4, 3);
lean_closure_set(x_6, 0, x_4);
lean_closure_set(x_6, 1, x_3);
lean_closure_set(x_6, 2, x_5);
x_7 = l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1___rarg(x_1, lean_box(0), x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Planar_quantilePrimitive(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_alloc_closure((void*)(l_Planar_quantilePrimitive___rarg), 5, 0);
return x_2;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_Real_Archimedean(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Algebra_Order_Floor_Ring(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_Finset_Lattice_Fold(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_Fintype_Basic(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_Fin_Basic(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Order_Fin_Basic(uint8_t builtin, lean_object*);
lean_object* initialize_Lean_Elab_Tactic_Omega(uint8_t builtin, lean_object*);
lean_object* initialize_Lean_Elab_Tactic_NormCast(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Planar_QuantileSplit(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_Real_Archimedean(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Algebra_Order_Floor_Ring(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_Finset_Lattice_Fold(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_Fintype_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_Fin_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Order_Fin_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Omega(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_NormCast(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg___closed__1 = _init_l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg___closed__1();
lean_mark_persistent(l_Finset_inf___at_Planar_quantilePrimitive___spec__2___rarg___closed__1);
l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1___rarg___closed__1 = _init_l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1___rarg___closed__1();
lean_mark_persistent(l_Finset_inf_x27___at_Planar_quantilePrimitive___spec__1___rarg___closed__1);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
