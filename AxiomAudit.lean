import Planar

/-! Axiom audit for each principal link and the final unconditional result. -/

#check Planar.doublyStochastic_rounding_clog
#check Planar.exists_copula_lift
#check Planar.planar_equal_weight_approximation_clog
#check Planar.planar_gates_of_hell_bound

#print axioms Planar.quantile_split_exists_nat
#print axioms Planar.cumulative_rounding
#print axioms Planar.permutation_of_unit_cdfs
#print axioms Planar.doublyStochastic_rounding_clog
#print axioms Planar.exists_rightQuantileCut
#print axioms Planar.randomizedCDF_uniform
#print axioms Planar.rightQuantile_map_volume
#print axioms Planar.exists_copula_lift
#print axioms Planar.exists_permuton_closedStarBound_clog
#print axioms Planar.closedStarBound_lowerStarBound
#print axioms Planar.lowerStarBound_map_empirical
#print axioms Planar.lowerStarBound_rect_diff
#print axioms Planar.exists_equalWeight_lowerStarBound_clog
#print axioms Planar.planar_equal_weight_approximation_clog
#print axioms Planar.planar_gates_of_hell_bound
