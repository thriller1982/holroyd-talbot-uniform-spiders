import Uniform.Theorem
import Uniform.Regression
import Uniform.LeafFormula
import Uniform.Rank
import Uniform.Boundary
import Uniform.Arithmetic
import Uniform.TraceFibre
import Uniform.CentrePhase
import Uniform.CentrePacking
import Uniform.PathCounting
import Uniform.DepthEight
import Uniform.PairedEndpoint

/- Audit of the main graph theorem, rank, and the proof reductions. -/

#print axioms Uniform.minimumRank_exact
#print axioms Uniform.every_leaf_star_eq_end
#print axioms Uniform.standard_projection_exists
#print axioms Uniform.centreOff_standardTrace
#print axioms Uniform.lift_to_trace_family
#print axioms Uniform.trace_mass_split
#print axioms Uniform.traceObjects_intersect
#print axioms Uniform.Erasure.erasure_preserves_completion_mass
#print axioms Uniform.PathCounting.pathForest_completion_compare
#print axioms Uniform.DepthEight.cross_graph_row
#print axioms Uniform.Arithmetic.depth_eight_present_flow
#print axioms Uniform.Capacity.depth8_card_le
#print axioms Uniform.PairedEndpoint.weighted_path_endpoints
#print axioms Uniform.CentrePhase.centre_replacement_row
#print axioms Uniform.CentrePhase.centre_replacement_fingerprint
#print axioms Uniform.PairedEndpoint.forest_fibre_card
#print axioms Uniform.PairedEndpoint.forest_projected_bound
#print axioms Uniform.CentrePhase.centre_replacement_card
#print axioms Uniform.CentrePacking.long_centre_erasure
#print axioms Uniform.CentrePacking.long_family_to_centre_erased
#print axioms Uniform.graph_holroydTalbot
#print axioms Uniform.graph_leaf_star_attains
#print axioms Uniform.ShortArms.depthFour_star_bound
#print axioms Uniform.DepthEightJoint.depth8_joint_card
#print axioms Uniform.DepthEightProjection.remove_interiors
#print axioms Uniform.DepthEightWeight.slide_completion_weight
#print axioms Uniform.DepthEightFinish.depth_eight_star_bound
#print axioms Uniform.LongBound.long_star_bound
#print axioms Uniform.ForestErasure.forest_intersecting_bound
#print axioms Uniform.Regression.critical_depth_eight_applies
#print axioms Uniform.Regression.critical_depth_eight_above
#print axioms Uniform.Regression.critical_long_arm_above
#print axioms Uniform.Arithmetic.separate_present_obstruction
#print axioms Uniform.LeafFormula.pathCoeff_eq_path
#print axioms Uniform.LeafFormula.forestCoeff_eq_polynomialProduct
#print axioms Uniform.LeafFormula.leaf_star_formula
