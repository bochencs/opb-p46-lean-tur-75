import Solution

noncomputable section
open Filter TUR Real
open scoped ENNReal Topology
namespace Dual

def test (j f b t : ℝ) := j*t - f*(exp t - 1) - b*(exp (-t) - 1)
def cost (j f b : ℝ) := ⨆ t, ENNReal.ofReal (test j f b t)

theorem reflected (j f b : ℝ) : cost (-j) b f = cost j f b := by
  unfold cost
  rw [← (Equiv.neg ℝ).iSup_comp (g := fun t => ENNReal.ofReal (test (-j) b f t))]
  refine iSup_congr fun t => congrArg ENNReal.ofReal ?_
  simp [test]; ring

theorem optimum {j f b t : ℝ} (hf : 0 ≤ f) (hb : 0 ≤ b)
    (he : f*exp t - b*exp (-t) = j) : cost j f b = ENNReal.ofReal (test j f b t) := by
  apply le_antisymm _ (le_iSup (fun u => ENNReal.ofReal (test j f b u)) t)
  apply iSup_le
  intro u
  have hh (v w : ℝ) : (v-w+1) * exp w ≤ exp v := by
    have h := add_one_le_exp (v-w)
    rw [exp_sub, le_div_iff₀ (exp_pos _)] at h
    exact h
  apply ENNReal.ofReal_le_ofReal
  unfold test
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left (hh u t) hf,
    mul_le_mul_of_nonneg_left (hh (-u) (-t)) hb]

theorem positive (j f b : ℝ) (hf : 0 < f) (hb : 0 < b) :
    cost j f b = ENNReal.ofReal (psi j (f-b) (2 * √(f*b))) := by
  let a := 2 * √(f*b)
  have ha : 0 < a := by unfold a; positivity
  let shift := arsinh ((f-b)/a)
  have hs : shift = log (f/√(f*b)) := by
    have he := edge_parabola.2 f b hf hb
    rw [log_div hf.ne' hb.ne'] at he
    rw [log_div hf.ne' (by positivity), log_sqrt (by positivity), log_mul hf.ne' hb.ne']
    unfold shift a; linarith
  have he (u : ℝ) : f * exp (u-shift) = √(f*b) * exp u ∧
      b * exp (-(u-shift)) = √(f*b) * exp (-u) := by
    rw [hs, neg_sub, exp_sub, exp_sub, exp_log (by positivity), exp_neg]
    have hr : 0 < √(f*b) := by positivity
    constructor
    · field_simp
    · field_simp; simp [sq_sqrt (mul_pos hb hf).le]
  let u := arsinh (j/a)
  have hd : f*exp (u-shift) - b*exp (-(u-shift)) = j := by
    rw [(he u).1,(he u).2]
    calc
      _ = a * sinh u := by rw [sinh_eq]; unfold a; ring
      _ = j := by rw [show sinh u = j/a from sinh_arsinh _,mul_div_cancel₀ _ ha.ne']
  have hr (v : ℝ) : √(a^2+v^2) = a * cosh (arsinh (v/a)) := by
    rw [cosh_arsinh, show 1+(v/a)^2 = (a^2+v^2)/a^2 by field_simp,
      sqrt_div (by positivity), sqrt_sq ha.le]
    field_simp
  have hbase : √(a^2+(f-b)^2) = f+b := by
    rw [show a^2+(f-b)^2 = (f+b)^2 by
      unfold a; rw [mul_pow, sq_sqrt (by positivity)]; ring, sqrt_sq (by positivity)]
  rw [optimum hf.le hb.le hd]
  congr 1
  change test j f b (u-shift) = psi j (f-b) a
  rw [test,psi,hbase,hr,cosh_eq,mul_sub f,mul_sub b,(he u).1,(he u).2]
  unfold u shift a
  ring

theorem negative (j f : ℝ) (hj : j < 0) (hf : 0 ≤ f) : cost j f 0 = ∞ := by
  by_contra hn
  let t := ((cost j f 0).toReal + 1) / j
  have ht : t ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hj.le
  have hl := le_iSup (fun u => ENNReal.ofReal (test j f 0 u)) t
  have hu : test j f 0 t ≤ (cost j f 0).toReal := (ENNReal.ofReal_le_iff_le_toReal hn).mp hl
  have he : j*t = (cost j f 0).toReal + 1 := mul_div_cancel₀ _ hj.ne
  unfold test at hu
  linarith [mul_nonpos_of_nonneg_of_nonpos hf (sub_nonpos.mpr (exp_le_one_iff.mpr ht))]

theorem one_way (j f : ℝ) (hf : 0 ≤ f) : cost j f 0 = poissonCost j f := by
  rcases lt_trichotomy j 0 with hj|hj|hj
  · simp [negative j f hj hf, poissonCost, hj]
  · subst j
    simp only [poissonCost, lt_self_iff_false, not_lt.mpr hf, or_self, ite_false, ite_true]
    apply le_antisymm
    · apply iSup_le; intro t; apply ENNReal.ofReal_le_ofReal
      unfold test; nlinarith [mul_nonneg hf (exp_pos t).le]
    · have h : Tendsto (fun t => ENNReal.ofReal (test 0 f 0 t)) atBot (𝓝 (ENNReal.ofReal f)) := by
        simp only [test,zero_mul,zero_sub,sub_zero]
        apply ENNReal.tendsto_ofReal
        simpa using ((tendsto_exp_atBot.sub_const 1).const_mul f).neg
      exact le_of_tendsto h (Eventually.of_forall fun t => le_iSup (fun u => ENNReal.ofReal (test 0 f 0 u)) t)
  · simp only [poissonCost, not_lt.mpr hj.le, not_lt.mpr hf, or_self, ite_false,hj.ne']
    rcases hf.eq_or_lt with he|he
    · subst f
      rw [← reflected, negative _ _ (by linarith) le_rfl]; simp
    · rw [ite_eq_right_iff.mpr (by intro h; exact (he.ne' h).elim)]
      have hm : f * exp (log (j/f)) = j := by rw [exp_log (by positivity),mul_div_cancel₀ _ he.ne']
      rw [optimum hf le_rfl (t := log (j/f)) (by simp [hm])]
      congr 1; unfold test; linarith

theorem duality (j f b : ℝ) (hf : 0 ≤ f) (hb : 0 ≤ b) : edgeCost j f b = cost j f b := by
  simp only [edgeCost, not_lt.mpr hf, not_lt.mpr hb, or_self,ite_false]
  split <;> rename_i h
  · subst f; rw [← reflected,one_way _ _ hb]
    split <;> rename_i hj
    · rfl
    · simp [poissonCost, show -j < 0 by linarith]
  split <;> rename_i h'
  · subst b; rw [one_way _ _ hf]
    split <;> rename_i hj
    · rfl
    · simp [poissonCost,lt_of_not_ge hj]
  exact (positive j f b (hf.lt_of_ne (Ne.symm h)) (hb.lt_of_ne (Ne.symm h'))).symm

end Dual
end

noncomputable section
open TUR Filter Real
open scoped ENNReal
namespace Dual
variable {n : ℕ} (M : Network n)

def valid (v : Empirical n) := Density v.1 ∧ Conservative M v.2

theorem closed_valid : IsClosed {v | valid M v} := by
  simp only [valid, Density, Conservative, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun x => isClosed_le ?_ ?_)
    (isClosed_eq ?_ ?_)) (IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq ?_ ?_) (IsClosed.inter (isClosed_iInter fun x => isClosed_eq ?_ ?_)
        (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq ?_ ?_)))
  all_goals fun_prop

def sumCost (v : Empirical n) := ∑ x, ∑ y, if x < y then
  cost (v.2 x y) (v.1 x * M.rate x y) (v.1 y * M.rate y x) else 0

theorem sum_lower : LowerSemicontinuous (sumCost M) := by
  unfold sumCost
  apply lowerSemicontinuous_sum; intro x _
  apply lowerSemicontinuous_sum; intro y _
  split
  · unfold cost
    apply lowerSemicontinuous_iSup; intro t
    apply Continuous.lowerSemicontinuous
    apply ENNReal.continuous_ofReal.comp
    unfold test; fun_prop
  · exact lowerSemicontinuous_const

theorem sublevel (a : ℝ≥0∞) (ha : a ≠ ∞) : {v | jointRate M v ≤ a} =
    {v | valid M v} ∩ {v | sumCost M v ≤ a} := by
  ext v
  by_cases hv : valid M v
  · have he : jointRate M v = sumCost M v := by
      unfold jointRate sumCost
      rw [ite_eq_left (show Density v.1 ∧ Conservative M v.2 from hv)]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [duality _ _ _ (mul_nonneg (hv.1.1 x) (M.rate_nonneg x y))
        (mul_nonneg (hv.1.1 y) (M.rate_nonneg y x))]
    simp [hv,he]
  · have he : jointRate M v = ∞ := by unfold jointRate; exact ite_eq_right hv
    simp [hv,he,ha]

theorem lower : LowerSemicontinuous (jointRate M) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  by_cases ha : a = ∞
  · simp [ha]
  change IsClosed {v | jointRate M v ≤ a}
  rw [sublevel M a ha]
  exact (closed_valid M).inter ((sum_lower M).isClosed_preimage a)

theorem coercive {a : ℝ≥0∞} (ha : a ≠ ∞) {j f b : ℝ} (hf : 0 ≤ f) (hb : 0 ≤ b)
    (h : cost j f b ≤ a) : |j| ≤ a.toReal + (f+b)*exp 1 := by
  have he (t : ℝ) : test j f b t ≤ a.toReal := (ENNReal.ofReal_le_iff_le_toReal ha).mp
    ((le_iSup (fun t => ENNReal.ofReal (test j f b t)) t).trans h)
  have hl := he (-1)
  have hu := he 1
  unfold test at hl hu
  rw [neg_neg] at hl
  have hm := exp_le_exp.mpr (show (-1:ℝ) ≤ 1 by norm_num)
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hm hf, mul_le_mul_of_nonneg_left hm hb]

def bound (a : ℝ≥0∞) (x y : State n) := a.toReal + (M.rate x y + M.rate y x) * exp 1

theorem compact (a : ℝ≥0∞) (ha : a ≠ ∞) : IsCompact {v | jointRate M v ≤ a} := by
  refine (isCompact_Icc (a := ((0 : State n → ℝ), -bound M a))
    (b := ((1 : State n → ℝ), bound M a))).of_isClosed_subset ((lower M).isClosed_preimage a) ?_
  intro v hv
  change v ∈ {v | jointRate M v ≤ a} at hv
  rw [sublevel M a ha] at hv
  have hd := hv.1.1
  have hj := hv.1.2
  have hp (x) : v.1 x ≤ 1 := (Finset.single_le_sum (f := v.1) (fun y _ => hd.1 y)
    (Finset.mem_univ x)).trans_eq hd.2
  have hf (x y) := mul_nonneg (hd.1 x) (M.rate_nonneg x y)
  have hr (x y) := mul_le_of_le_one_left (M.rate_nonneg x y) (hp x)
  have hs (x y : State n) (hxy : x < y) : |v.2 x y| ≤ bound M a x y := by
    have he : cost (v.2 x y) (v.1 x * M.rate x y) (v.1 y * M.rate y x) ≤ a := by
      let F := fun i j => if i < j then cost (v.2 i j) (v.1 i * M.rate i j) (v.1 j * M.rate j i) else 0
      have hx : F x y ≤ ∑ i, ∑ j, F i j := (Finset.single_le_sum (f := F x)
        (fun _ _ => bot_le) (Finset.mem_univ y)).trans (Finset.single_le_sum
          (f := fun i => ∑ j, F i j) (fun _ _ => bot_le) (Finset.mem_univ x))
      exact (show _ = F x y by simp [F,hxy]).trans_le (hx.trans hv.2)
    exact (coercive ha (hf x y) (hf y x) he).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (add_le_add (hr x y) (hr y x)) (exp_pos _).le))
  have hall (x y : State n) : |v.2 x y| ≤ bound M a x y := by
    rcases lt_trichotomy x y with h|h|h
    · exact hs x y h
    · subst y
      rw [show v.2 x x = 0 by linarith [hj.1 x x],abs_zero,bound]
      have := M.rate_nonneg x x; positivity
    · rw [hj.1, abs_neg, bound, add_comm (M.rate x y)]
      exact hs y x h
  exact ⟨⟨hd.1,fun x y => (abs_le.mp (hall x y)).1⟩,⟨hp,fun x y => (abs_le.mp (hall x y)).2⟩⟩

end Dual
end

noncomputable section
open MeasureTheory Filter TUR
open scoped ENNReal
namespace Contraction
variable {n : ℕ} (M : Network n) (d : Weight n)

theorem continuous_contract : Continuous (contractCurrent d) := by
  unfold contractCurrent
  apply continuous_finsetSum; intro x _
  apply continuous_finsetSum; intro y _
  split <;> fun_prop

theorem measurable_empirical (T : ℝ) : Measurable (empirical (n := n) T) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro m
  have hm : Measurable (fun h : History n m => empirical T ⟨m,h⟩) := by
    apply measurable_from_prod_countable_right
    intro xs
    have hc (i : Fin (m+1)) : Measurable (fun ts : Dyson.Times m => holdingTime T ts i) := by
      unfold holdingTime; split <;> split <;> fun_prop
    unfold empirical
    dsimp only
    apply Measurable.prodMk
    · apply Measurable.of_eval; intro x
      apply Measurable.div_const
      convert Finset.measurable_fun_sum (f := fun k (ts : Dyson.Times m) => if xs k = x then holdingTime T ts k else 0) Finset.univ ?_ using 1
      intro i _
      split <;> fun_prop
    · exact measurable_const (a := (empirical T ⟨m,xs,0⟩).2)
  exact hm hs

theorem contract_eq (T : ℝ) (h : TUR.Path n) :
    contractCurrent d (empirical T h) = jumpSum d h / T := by
  have single (a b : State n) : (∑ x, ∑ y, if x < y then d.val x y *
      ((if a = x ∧ b = y then (1:ℝ) else 0) - (if a = y ∧ b = x then 1 else 0)) else 0) = d.val a b := by
    have hi (x y : State n) : (if x < y then d.val x y *
        ((if a = x ∧ b = y then (1:ℝ) else 0) - (if a = y ∧ b = x then 1 else 0)) else 0) =
        (if a = x then if b = y then if x < y then d.val x y else 0 else 0 else 0) -
        (if b = x then if a = y then if x < y then d.val x y else 0 else 0 else 0) := by
      by_cases hxy : x < y <;> simp [hxy, mul_sub, ite_and]
      split_ifs <;> rfl
    simp only [hi, Finset.sum_sub_distrib, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rcases lt_trichotomy a b with hab|hab|hab
    · simp [hab,not_lt.mpr hab.le]
    · subst b; simp; linarith [d.antisymm a a]
    · simp [hab,not_lt.mpr hab.le, ← d.antisymm a b]
  unfold jumpSum
  rw [← Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => single (h.2.1 k.castSucc) (h.2.1 k.succ))]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin h.1)) (t := Finset.univ (α := State n))]
  unfold contractCurrent empirical
  simp only [Finset.sum_div, Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split <;> simp only [← Finset.sum_div, ← mul_div_assoc, zero_div]

theorem inf_eq (s : Set ℝ) :
    sInf (currentRate M d '' s) = sInf (jointRate M '' (contractCurrent d ⁻¹' s)) := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨v,hv,rfl⟩
    exact (sInf_le (Set.mem_image_of_mem (currentRate M d) (show contractCurrent d v ∈ s from hv))).trans
      (iInf_le (fun w : {w : Empirical n // contractCurrent d w = contractCurrent d v} =>
        jointRate M w.val) ⟨v,rfl⟩)
  · apply le_sInf
    rintro _ ⟨z,hz,rfl⟩
    apply le_iInf
    intro v
    exact sInf_le ⟨v.val, show contractCurrent d v.val ∈ s from v.property.symm ▸ hz,rfl⟩

theorem compact_rate (hl : LowerSemicontinuous (jointRate M))
    (hk : ∀ a : ℝ≥0∞, a ≠ ∞ → IsCompact {x | jointRate M x ≤ a})
    (a : ℝ≥0∞) (ha : a ≠ ∞) : IsCompact {z | currentRate M d z ≤ a} := by
  suffices {z | currentRate M d z ≤ a} = contractCurrent d '' {x | jointRate M x ≤ a} by
    rw [this]; exact (hk a ha).image (continuous_contract d)
  ext z
  constructor
  · intro hz
    obtain ⟨b,hab,hb⟩ := exists_between (lt_top_iff_ne_top.mpr ha)
    have hi : currentRate M d z < b := lt_of_le_of_lt hz hab
    obtain ⟨v,hv⟩ := iInf_lt_iff.mp hi
    let K := {x | jointRate M x ≤ b} ∩ {x | contractCurrent d x = z}
    have hc : IsCompact K := (hk b hb.ne).inter_right
      (isClosed_eq (continuous_contract d) continuous_const)
    obtain ⟨w,hw,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
      (show K.Nonempty from ⟨v.val,hv.le,v.property⟩) hc (hl.lowerSemicontinuousOn K)
    refine ⟨w,le_trans ?_ (show currentRate M d z ≤ a from hz),hw.2⟩
    apply le_iInf
    intro u
    rcases le_total (jointRate M u.val) b with hu|hu
    · exact hmin ⟨hu,u.property⟩
    · exact le_trans hw.1 hu
  · rintro ⟨v,hv,rfl⟩
    exact (iInf_le (fun u : {u : Empirical n // contractCurrent d u = contractCurrent d v} =>
      jointRate M u.val) ⟨v,rfl⟩).trans hv

theorem current_ldp (h : HasLDP (fun T => (pathLaw M T).map (empirical T)) (jointRate M)) :
    HasLDP (fun T => (pathLaw M T).map (fun h => jumpSum d h / T)) (currentRate M d) := by
  have hc := continuous_contract d
  have hk := compact_rate M d h.1 h.2.1
  have hm (T : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
      (pathLaw M T).map (fun h => jumpSum d h / T) s =
      (pathLaw M T).map (empirical T) (contractCurrent d ⁻¹' s) := by
    rw [← show contractCurrent d ∘ empirical T = (fun h => jumpSum d h / T) from funext (contract_eq d T),
      ← Measure.map_map hc.measurable (measurable_empirical T), Measure.map_apply hc.measurable hs]
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr ?_, hk, ?_, ?_⟩
  · intro a
    by_cases ha : a = ∞
    · simp [ha]
    · exact (hk a ha).isClosed
  · intro s hs
    simp_rw [inf_eq M d s, fun T => hm T s hs.measurableSet]
    exact h.2.2.1 _ (hs.preimage hc)
  · intro s hs
    simp_rw [inf_eq M d s, fun T => hm T s hs.measurableSet]
    exact h.2.2.2 _ (hs.preimage hc)

theorem remaining (h : HasLDP (fun T => (pathLaw M T).map (empirical T)) (jointRate M)) :
    (∀ T : ℝ, 0 ≤ T → IsProbabilityMeasure (pathLaw M T)) ∧
    HasLDP (fun T => (pathLaw M T).map (empirical T)) (jointRate M) ∧
    HasLDP (fun T => (pathLaw M T).map (fun h => jumpSum d h / T)) (currentRate M d) ∧
    (meanCurrent M d ≠ 0 → ∀ j : ℝ,
      currentRate M d j ≤ ENNReal.ofReal
        (entropy M * (j-meanCurrent M d)^2 / (4 * (meanCurrent M d)^2))) :=
  ⟨(tilted_path_bridge M d).1,h,current_ldp M d h,contracted_parabola M d⟩

end Contraction
end

noncomputable section
open TUR MeasureTheory Filter
open scoped ENNReal

theorem large_deviations_of_bounds {n : ℕ} (M : Network n) (d : Weight n)
    (lower_bound : ∀ G : Set (Empirical n), IsOpen G →
      -(↑(sInf (jointRate M '' G)) : EReal) ≤ Filter.liminf (fun T : ℝ =>
        (↑(T⁻¹) : EReal) * ENNReal.log ((pathLaw M T).map (empirical T) G)) atTop)
    (upper_bound : ∀ F : Set (Empirical n), IsClosed F →
      Filter.limsup (fun T : ℝ => (↑(T⁻¹) : EReal) *
        ENNReal.log ((pathLaw M T).map (empirical T) F)) atTop ≤
        -(↑(sInf (jointRate M '' F)) : EReal)) :
    (∀ T : ℝ, 0 ≤ T → IsProbabilityMeasure (pathLaw M T)) ∧
    HasLDP (fun T => (pathLaw M T).map (empirical T)) (jointRate M) ∧
    HasLDP (fun T => (pathLaw M T).map (fun h => jumpSum d h / T)) (currentRate M d) ∧
    (meanCurrent M d ≠ 0 → ∀ j : ℝ,
      currentRate M d j ≤ ENNReal.ofReal
        (entropy M * (j-meanCurrent M d)^2 / (4 * (meanCurrent M d)^2))) :=
  Contraction.remaining M d ⟨Dual.lower M, Dual.compact M, lower_bound, upper_bound⟩

end

#print axioms Dual.duality
#print axioms Dual.lower
#print axioms Dual.compact
#print axioms Contraction.current_ldp
#print axioms large_deviations_of_bounds
