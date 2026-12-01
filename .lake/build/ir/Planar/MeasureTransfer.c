// Lean compiler output
// Module: Planar.MeasureTransfer
// Imports: Init Mathlib.MeasureTheory.Constructions.UnitInterval Mathlib.MeasureTheory.Measure.Real Mathlib.MeasureTheory.Measure.Dirac Mathlib.MeasureTheory.Measure.Prod Mathlib.Order.UpperLower.Basic Mathlib.Algebra.BigOperators.Fin Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Tactic.Tauto Mathlib.Tactic.FieldSimp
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
LEAN_EXPORT lean_object* l_Planar_measureMatrixPrefix___lambda__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Mathlib_Data_Real_Basic_0__Real_zero;
LEAN_EXPORT lean_object* l_Planar_measureMatrixPrefix___lambda__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1___closed__1;
lean_object* l_Nat_cast___at_Real_instNatCast___spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Planar_cdf2___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Multiset_map___rarg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__1___boxed(lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_579_(lean_object*);
static lean_object* l_Planar_measureMatrixPrefix___closed__1;
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Multiset_sum___at_Planar_measureMatrixPrefix___spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Planar_measureMatrixPrefix(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__3___rarg(lean_object*, lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_664_(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_measureMatrixPrefix___lambda__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_id___rarg___boxed(lean_object*);
lean_object* l_List_ofFn___rarg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_measureCellMatrix(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_measureMatrixPrefix___lambda__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_foldrTR___rarg(lean_object*, lean_object*, lean_object*);
static lean_object* l_Multiset_sum___at_Planar_measureMatrixPrefix___spec__2___closed__1;
LEAN_EXPORT lean_object* l_Planar_cdf2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__1___rarg(lean_object*, lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(lean_object*, lean_object*);
lean_object* l_List_finRange___lambda__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__3(lean_object*);
lean_object* l_WithTop_recTopCoe___rarg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_measureCellMatrix___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_id___rarg___boxed), 1, 0);
return x_1;
}
}
LEAN_EXPORT lean_object* l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_3 = lean_apply_1(x_1, lean_box(0));
x_4 = l___private_Mathlib_Data_Real_Basic_0__Real_zero;
x_5 = l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1___closed__1;
x_6 = l_WithTop_recTopCoe___rarg(x_4, x_5, x_3);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Planar_cdf2(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1(x_1, lean_box(0));
return x_4;
}
}
LEAN_EXPORT lean_object* l_Planar_cdf2___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Planar_cdf2(x_1, x_2, x_3);
lean_dec(x_3);
lean_dec(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Planar_measureCellMatrix(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; 
x_5 = l_Nat_cast___at_Real_instNatCast___spec__2(x_2);
x_6 = l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1(x_1, lean_box(0));
lean_inc(x_6);
x_7 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_579_(x_6);
lean_inc(x_7);
lean_inc(x_6);
x_8 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_6, x_7);
x_9 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_8, x_7);
x_10 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_9, x_6);
x_11 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_664_(x_5, x_10);
return x_11;
}
}
LEAN_EXPORT lean_object* l_Planar_measureCellMatrix___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Planar_measureCellMatrix(x_1, x_2, x_3, x_4);
lean_dec(x_4);
lean_dec(x_3);
return x_5;
}
}
static lean_object* _init_l_Multiset_sum___at_Planar_measureMatrixPrefix___spec__2___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_), 2, 0);
return x_1;
}
}
LEAN_EXPORT lean_object* l_Multiset_sum___at_Planar_measureMatrixPrefix___spec__2(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; 
x_2 = l_Multiset_sum___at_Planar_measureMatrixPrefix___spec__2___closed__1;
x_3 = l___private_Mathlib_Data_Real_Basic_0__Real_zero;
x_4 = l_List_foldrTR___rarg(x_2, x_3, x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__1___rarg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_3 = l_Multiset_map___rarg(x_2, x_1);
x_4 = lean_alloc_closure((void*)(l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_), 2, 0);
x_5 = l___private_Mathlib_Data_Real_Basic_0__Real_zero;
x_6 = l_List_foldrTR___rarg(x_4, x_5, x_3);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__1(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_alloc_closure((void*)(l_Finset_sum___at_Planar_measureMatrixPrefix___spec__1___rarg), 2, 0);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__3___rarg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_3 = l_Multiset_map___rarg(x_2, x_1);
x_4 = lean_alloc_closure((void*)(l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_), 2, 0);
x_5 = l___private_Mathlib_Data_Real_Basic_0__Real_zero;
x_6 = l_List_foldrTR___rarg(x_4, x_5, x_3);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__3(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_alloc_closure((void*)(l_Finset_sum___at_Planar_measureMatrixPrefix___spec__3___rarg), 2, 0);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Planar_measureMatrixPrefix___lambda__1(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
uint8_t x_6; 
x_6 = lean_nat_dec_lt(x_1, x_2);
if (x_6 == 0)
{
lean_object* x_7; 
lean_dec(x_5);
lean_dec(x_4);
lean_dec(x_1);
x_7 = l___private_Mathlib_Data_Real_Basic_0__Real_zero;
return x_7;
}
else
{
uint8_t x_8; 
x_8 = lean_nat_dec_lt(x_5, x_3);
if (x_8 == 0)
{
lean_object* x_9; 
lean_dec(x_5);
lean_dec(x_4);
lean_dec(x_1);
x_9 = l___private_Mathlib_Data_Real_Basic_0__Real_zero;
return x_9;
}
else
{
lean_object* x_10; 
x_10 = lean_apply_2(x_4, x_1, x_5);
return x_10;
}
}
}
}
LEAN_EXPORT lean_object* l_Planar_measureMatrixPrefix___lambda__2(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; lean_object* x_8; 
x_7 = lean_alloc_closure((void*)(l_Planar_measureMatrixPrefix___lambda__1___boxed), 5, 4);
lean_closure_set(x_7, 0, x_6);
lean_closure_set(x_7, 1, x_1);
lean_closure_set(x_7, 2, x_2);
lean_closure_set(x_7, 3, x_3);
x_8 = l_Finset_sum___at_Planar_measureMatrixPrefix___spec__1___rarg(x_5, x_7);
return x_8;
}
}
static lean_object* _init_l_Planar_measureMatrixPrefix___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_List_finRange___lambda__1___boxed), 1, 0);
return x_1;
}
}
LEAN_EXPORT lean_object* l_Planar_measureMatrixPrefix(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_5 = l_Planar_measureMatrixPrefix___closed__1;
lean_inc(x_1);
x_6 = l_List_ofFn___rarg(x_1, x_5);
lean_inc(x_6);
x_7 = lean_alloc_closure((void*)(l_Planar_measureMatrixPrefix___lambda__2___boxed), 6, 5);
lean_closure_set(x_7, 0, x_3);
lean_closure_set(x_7, 1, x_4);
lean_closure_set(x_7, 2, x_2);
lean_closure_set(x_7, 3, x_1);
lean_closure_set(x_7, 4, x_6);
x_8 = l_Finset_sum___at_Planar_measureMatrixPrefix___spec__3___rarg(x_6, x_7);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__1___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Finset_sum___at_Planar_measureMatrixPrefix___spec__1(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Finset_sum___at_Planar_measureMatrixPrefix___spec__3___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Finset_sum___at_Planar_measureMatrixPrefix___spec__3(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Planar_measureMatrixPrefix___lambda__1___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_Planar_measureMatrixPrefix___lambda__1(x_1, x_2, x_3, x_4, x_5);
lean_dec(x_3);
lean_dec(x_2);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Planar_measureMatrixPrefix___lambda__2___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Planar_measureMatrixPrefix___lambda__2(x_1, x_2, x_3, x_4, x_5, x_6);
lean_dec(x_4);
return x_7;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_MeasureTheory_Constructions_UnitInterval(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_MeasureTheory_Measure_Real(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_MeasureTheory_Measure_Dirac(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_MeasureTheory_Measure_Prod(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Order_UpperLower_Basic(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Algebra_BigOperators_Fin(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Tactic_Linarith(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Tactic_NormNum(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Tactic_Ring(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Tactic_Tauto(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Tactic_FieldSimp(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Planar_MeasureTransfer(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_MeasureTheory_Constructions_UnitInterval(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_MeasureTheory_Measure_Real(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_MeasureTheory_Measure_Dirac(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_MeasureTheory_Measure_Prod(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Order_UpperLower_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Algebra_BigOperators_Fin(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Tactic_Linarith(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Tactic_NormNum(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Tactic_Ring(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Tactic_Tauto(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Tactic_FieldSimp(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1___closed__1 = _init_l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1___closed__1();
lean_mark_persistent(l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1___closed__1);
l_Multiset_sum___at_Planar_measureMatrixPrefix___spec__2___closed__1 = _init_l_Multiset_sum___at_Planar_measureMatrixPrefix___spec__2___closed__1();
lean_mark_persistent(l_Multiset_sum___at_Planar_measureMatrixPrefix___spec__2___closed__1);
l_Planar_measureMatrixPrefix___closed__1 = _init_l_Planar_measureMatrixPrefix___closed__1();
lean_mark_persistent(l_Planar_measureMatrixPrefix___closed__1);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
