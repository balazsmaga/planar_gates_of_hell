// Lean compiler output
// Module: Planar.Discrepancy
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
LEAN_EXPORT lean_object* l_Planar_rectangleValue___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_abs___at_Real_nnabs___spec__1(lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_579_(lean_object*);
LEAN_EXPORT lean_object* l_Planar_rectangleValue(lean_object*, lean_object*, lean_object*);
lean_object* l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_starValue(lean_object*, lean_object*, lean_object*);
lean_object* l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_starValue___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Planar_rectangleValue(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_4 = l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1(x_1, lean_box(0));
x_5 = l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1(x_2, lean_box(0));
x_6 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_579_(x_5);
x_7 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_4, x_6);
x_8 = l_abs___at_Real_nnabs___spec__1(x_7);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Planar_rectangleValue___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Planar_rectangleValue(x_1, x_2, x_3);
lean_dec(x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Planar_starValue(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_4 = l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1(x_1, lean_box(0));
x_5 = l_MeasureTheory_Measure_real___at_Planar_cdf2___spec__1(x_2, lean_box(0));
x_6 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_579_(x_5);
x_7 = l_Real_definition____x40_Mathlib_Data_Real_Basic___hyg_471_(x_4, x_6);
x_8 = l_abs___at_Real_nnabs___spec__1(x_7);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Planar_starValue___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Planar_starValue(x_1, x_2, x_3);
lean_dec(x_3);
return x_4;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Planar_MeasureTransfer(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Planar_Discrepancy(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Planar_MeasureTransfer(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
