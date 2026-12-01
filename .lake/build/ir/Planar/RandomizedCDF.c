// Lean compiler output
// Module: Planar.RandomizedCDF
// Imports: Init Planar.MeasureTransfer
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
LEAN_EXPORT lean_object* l_Planar_randomizedCDF(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_marginalLeft___boxed(lean_object*, lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_579_(lean_object*);
LEAN_EXPORT lean_object* l_Planar_marginalLeft(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_marginalRight(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_marginalRight___boxed(lean_object*, lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_664_(lean_object*, lean_object*);
lean_object* l_id___rarg___boxed(lean_object*);
static lean_object* l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1___closed__1;
LEAN_EXPORT lean_object* l_Planar_randomizedCDFReal(lean_object*, lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(lean_object*, lean_object*);
lean_object* l_WithTop_recTopCoe___rarg(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_id___rarg___boxed), 1, 0);
return x_1;
}
}
LEAN_EXPORT lean_object* l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_3 = lean_apply_1(x_1, lean_box(0));
x_4 = l___private_Mathlib_Data_Real_Basic_0__Real_zero;
x_5 = l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1___closed__1;
x_6 = l_WithTop_recTopCoe___rarg(x_4, x_5, x_3);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Planar_marginalLeft(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1(x_1, lean_box(0));
return x_3;
}
}
LEAN_EXPORT lean_object* l_Planar_marginalLeft___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Planar_marginalLeft(x_1, x_2);
lean_dec(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Planar_marginalRight(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1(x_1, lean_box(0));
return x_3;
}
}
LEAN_EXPORT lean_object* l_Planar_marginalRight___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Planar_marginalRight(x_1, x_2);
lean_dec(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Planar_randomizedCDFReal(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_3 = l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1(x_1, lean_box(0));
x_4 = lean_ctor_get(x_2, 1);
lean_inc(x_4);
lean_dec(x_2);
lean_inc(x_3);
x_5 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_579_(x_3);
lean_inc(x_3);
x_6 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_3, x_5);
x_7 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_664_(x_4, x_6);
x_8 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_3, x_7);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Planar_randomizedCDF(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Planar_randomizedCDFReal(x_1, x_3);
return x_4;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Planar_MeasureTransfer(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Planar_RandomizedCDF(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Planar_MeasureTransfer(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1___closed__1 = _init_l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1___closed__1();
lean_mark_persistent(l_MeasureTheory_Measure_real___at_Planar_marginalLeft___spec__1___closed__1);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
