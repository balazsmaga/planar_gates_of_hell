// Lean compiler output
// Module: Planar.TreeCorridor
// Imports: Init Mathlib.Data.Real.Basic Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Tactic.Linarith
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
extern lean_object* l___private_Mathlib_Data_Real_Basic_0__Real_zero;
LEAN_EXPORT lean_object* l_Planar_ScalarTree_height___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Planar_ScalarTree_height(lean_object*);
LEAN_EXPORT lean_object* l___private_Planar_TreeCorridor_0__Planar_ScalarTree_prefixSum_match__1_splitter___rarg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Planar_TreeCorridor_0__Planar_ScalarTree_total_match__1_splitter(lean_object*);
lean_object* l_List_appendTR___rarg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_ScalarTree_size___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Planar_TreeCorridor_0__Planar_ScalarTree_total_match__1_splitter___rarg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_ScalarTree_total(lean_object*);
LEAN_EXPORT lean_object* l_Planar_ScalarTree_total___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Planar_ScalarTree_leafValues(lean_object*);
LEAN_EXPORT lean_object* l_Planar_ScalarTree_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Planar_TreeCorridor_0__Planar_ScalarTree_prefixSum_match__1_splitter(lean_object*);
LEAN_EXPORT lean_object* l_Planar_ScalarTree_prefixSum(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_ScalarTree_prefixSum___boxed(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_ScalarTree_leafValues___boxed(lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_ScalarTree_total(lean_object* x_1) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_object* x_2; 
x_2 = lean_ctor_get(x_1, 0);
lean_inc(x_2);
return x_2;
}
else
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_3 = lean_ctor_get(x_1, 0);
x_4 = lean_ctor_get(x_1, 1);
x_5 = l_Planar_ScalarTree_total(x_3);
x_6 = l_Planar_ScalarTree_total(x_4);
x_7 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_5, x_6);
return x_7;
}
}
}
LEAN_EXPORT lean_object* l_Planar_ScalarTree_total___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Planar_ScalarTree_total(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Planar_ScalarTree_size(lean_object* x_1) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_object* x_2; 
x_2 = lean_unsigned_to_nat(1u);
return x_2;
}
else
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_3 = lean_ctor_get(x_1, 0);
x_4 = lean_ctor_get(x_1, 1);
x_5 = l_Planar_ScalarTree_size(x_3);
x_6 = l_Planar_ScalarTree_size(x_4);
x_7 = lean_nat_add(x_5, x_6);
lean_dec(x_6);
lean_dec(x_5);
return x_7;
}
}
}
LEAN_EXPORT lean_object* l_Planar_ScalarTree_size___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Planar_ScalarTree_size(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Planar_ScalarTree_height(lean_object* x_1) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_object* x_2; 
x_2 = lean_unsigned_to_nat(0u);
return x_2;
}
else
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; uint8_t x_7; 
x_3 = lean_ctor_get(x_1, 0);
x_4 = lean_ctor_get(x_1, 1);
x_5 = l_Planar_ScalarTree_height(x_3);
x_6 = l_Planar_ScalarTree_height(x_4);
x_7 = lean_nat_dec_le(x_5, x_6);
if (x_7 == 0)
{
lean_object* x_8; lean_object* x_9; 
lean_dec(x_6);
x_8 = lean_unsigned_to_nat(1u);
x_9 = lean_nat_add(x_5, x_8);
lean_dec(x_5);
return x_9;
}
else
{
lean_object* x_10; lean_object* x_11; 
lean_dec(x_5);
x_10 = lean_unsigned_to_nat(1u);
x_11 = lean_nat_add(x_6, x_10);
lean_dec(x_6);
return x_11;
}
}
}
}
LEAN_EXPORT lean_object* l_Planar_ScalarTree_height___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Planar_ScalarTree_height(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Planar_ScalarTree_leafValues(lean_object* x_1) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; 
x_2 = lean_ctor_get(x_1, 0);
x_3 = lean_box(0);
lean_inc(x_2);
x_4 = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(x_4, 0, x_2);
lean_ctor_set(x_4, 1, x_3);
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; 
x_5 = lean_ctor_get(x_1, 0);
x_6 = lean_ctor_get(x_1, 1);
x_7 = l_Planar_ScalarTree_leafValues(x_5);
x_8 = l_Planar_ScalarTree_leafValues(x_6);
x_9 = l_List_appendTR___rarg(x_7, x_8);
return x_9;
}
}
}
LEAN_EXPORT lean_object* l_Planar_ScalarTree_leafValues___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Planar_ScalarTree_leafValues(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Planar_ScalarTree_prefixSum(lean_object* x_1, lean_object* x_2) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_object* x_3; lean_object* x_4; uint8_t x_5; 
x_3 = lean_ctor_get(x_1, 0);
x_4 = lean_unsigned_to_nat(0u);
x_5 = lean_nat_dec_eq(x_2, x_4);
if (x_5 == 0)
{
lean_inc(x_3);
return x_3;
}
else
{
lean_object* x_6; 
x_6 = l___private_Mathlib_Data_Real_Basic_0__Real_zero;
return x_6;
}
}
else
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; uint8_t x_10; 
x_7 = lean_ctor_get(x_1, 0);
x_8 = lean_ctor_get(x_1, 1);
x_9 = l_Planar_ScalarTree_size(x_7);
x_10 = lean_nat_dec_le(x_2, x_9);
if (x_10 == 0)
{
lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; 
x_11 = l_Planar_ScalarTree_total(x_7);
x_12 = lean_nat_sub(x_2, x_9);
lean_dec(x_9);
x_13 = l_Planar_ScalarTree_prefixSum(x_8, x_12);
lean_dec(x_12);
x_14 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_11, x_13);
return x_14;
}
else
{
lean_dec(x_9);
x_1 = x_7;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Planar_ScalarTree_prefixSum___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Planar_ScalarTree_prefixSum(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l___private_Planar_TreeCorridor_0__Planar_ScalarTree_total_match__1_splitter___rarg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_object* x_4; lean_object* x_5; 
lean_dec(x_3);
x_4 = lean_ctor_get(x_1, 0);
lean_inc(x_4);
lean_dec(x_1);
x_5 = lean_apply_1(x_2, x_4);
return x_5;
}
else
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; 
lean_dec(x_2);
x_6 = lean_ctor_get(x_1, 0);
lean_inc(x_6);
x_7 = lean_ctor_get(x_1, 1);
lean_inc(x_7);
lean_dec(x_1);
x_8 = lean_apply_2(x_3, x_6, x_7);
return x_8;
}
}
}
LEAN_EXPORT lean_object* l___private_Planar_TreeCorridor_0__Planar_ScalarTree_total_match__1_splitter(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_alloc_closure((void*)(l___private_Planar_TreeCorridor_0__Planar_ScalarTree_total_match__1_splitter___rarg), 3, 0);
return x_2;
}
}
LEAN_EXPORT lean_object* l___private_Planar_TreeCorridor_0__Planar_ScalarTree_prefixSum_match__1_splitter___rarg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_object* x_5; lean_object* x_6; 
lean_dec(x_4);
x_5 = lean_ctor_get(x_1, 0);
lean_inc(x_5);
lean_dec(x_1);
x_6 = lean_apply_2(x_3, x_5, x_2);
return x_6;
}
else
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; 
lean_dec(x_3);
x_7 = lean_ctor_get(x_1, 0);
lean_inc(x_7);
x_8 = lean_ctor_get(x_1, 1);
lean_inc(x_8);
lean_dec(x_1);
x_9 = lean_apply_3(x_4, x_7, x_8, x_2);
return x_9;
}
}
}
LEAN_EXPORT lean_object* l___private_Planar_TreeCorridor_0__Planar_ScalarTree_prefixSum_match__1_splitter(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_alloc_closure((void*)(l___private_Planar_TreeCorridor_0__Planar_ScalarTree_prefixSum_match__1_splitter___rarg), 4, 0);
return x_2;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_Real_Basic(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Algebra_BigOperators_Group_List_Basic(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Tactic_Linarith(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Planar_TreeCorridor(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_Real_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Algebra_BigOperators_Group_List_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Tactic_Linarith(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
