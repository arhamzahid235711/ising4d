import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter Topology Finset Real

#check Real.tendsto_log_atTop
#check Real.tendsto_exp_atTop
#check tendsto_neg_atTop_iff
#check Filter.Tendsto.exp
#check tendsto_atBot.2
#check Filter.tendsto_atTop.2
#check tendsto_sum_nat_add
#check tendsto_sum_nat_add_iff
#check summable_iff_not_tendsto_nat_atTop_of_nonneg
#check not_summable_iff_tendsto_nat_atTop_of_nonneg
#check tendsto_atBot_add_left_of_ge
#check Filter.Tendsto.sub_atTop
#check Filter.Tendsto.sub_atBot
#check Filter.Tendsto.const_sub_atTop
#check tendsto_exp_atBot
#check Filter.Tendsto.mul_const
#check Filter.Tendsto.const_mul
#check Filter.Tendsto.comp
#check tendsto_nhdsWithin_iff
#check div_le_iff₀
#check pow_pos
#check Tendsto.pow
#check Filter.Tendsto.pow
#check Summable.of_norm_bounded_eventually

