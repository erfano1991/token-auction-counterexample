import TokenAuction.Paper

/-! Supplemental proofs for the counterexample and the rate criterion. -/

noncomputable section

namespace TokenAuction.AdditionalChecks

open Set TokenAuction TokenAuction.Paper

def zeroBid : Bid := ⟨0, le_rfl⟩
def oneBid : Bid := ⟨1, zero_le_one⟩
def halfBid : Bid := ⟨1/2, by norm_num⟩
def twoBid : Bid := ⟨2, by norm_num⟩

def firstIdeal : Law :=
  stdSimplexHomeomorphUnitInterval.symm ⟨3/4, by constructor <;> norm_num⟩

def secondIdeal : Law :=
  stdSimplexHomeomorphUnitInterval.symm ⟨1/4, by constructor <;> norm_num⟩

/-- A common open neighborhood of the whole nonnegative bid quadrant on
which the three printed functions, including the second bill, are smooth. -/
theorem smooth_open_extension (p r : ℝ) :
    let U : Set (ℝ × ℝ) := Ioi (-1) ×ˢ Ioi (-1)
    IsOpen U ∧ (∀ b c : ℝ, 0 ≤ b → 0 ≤ c → (b,c) ∈ U) ∧
    ContDiffOn ℝ ⊤ (fun v : ℝ × ℝ => allocation p r v.1 v.2) U ∧
    ContDiffOn ℝ ⊤ (fun v : ℝ × ℝ => payment p r v.1 v.2) U ∧
    ContDiffOn ℝ ⊤ (fun v : ℝ × ℝ => payment r p v.2 v.1) U := by
  refine ⟨isOpen_Ioi.prod isOpen_Ioi,?_,?_,?_,?_⟩
  · intro b c hb hc
    change -1 < b ∧ -1 < c
    constructor <;> linarith
  all_goals
    intro v hv
    have h₁ : -1 < v.1 := hv.1
    have h₂ : -1 < v.2 := hv.2
    have den₁ : 0 < 1 + v.1 := by linarith
    have den₂ : 0 < 1 + v.2 := by linarith
    apply ContDiffAt.contDiffWithinAt
    dsimp [allocation,mix,share,payment,score]
    fun_prop (disch := first | positivity | linarith)

/-- The numerical example, including equality of the entire token law. -/
theorem displayed_bids :
    let A := exampleAuction firstIdeal secondIdeal
    let x := pair halfBid oneBid
    let y := pair twoBid oneBid
    A.outcome x = A.outcome y ∧ (A.outcome x).val 1 = 35/72 ∧
    A.prices x true = 1/36 ∧ A.prices y true = 1/36 ∧
    A.prices x false = 1/24 ∧ A.prices y false = 1/48 := by
  obtain ⟨qx,qy,ax,ay,bx,by'⟩ := concrete_prices
  refine ⟨?_,qx,ax,ay,bx,by'⟩
  apply stdSimplexHomeomorphUnitInterval.injective
  exact Subtype.ext (qx.trans qy.symm)

/-- At a single fixed ideal profile and opposing bid, even the second
expected payment alone prevents a monotone relabeling of the first bid.
The target allocation is simplex-valued. The target bill can be infinite. -/
theorem single_slice_obstruction :
    ¬ ∃ (f : Bid → Bid) (q : Bid → Law) (price₂ : Bid → EReal),
      (∀ s t : Bid, s ≤ t → robust firstIdeal (q t) (q s)) ∧
      ∀ b : Bid,
        (exampleAuction firstIdeal secondIdeal).outcome (pair b oneBid) = q (f b) ∧
        ((exampleAuction firstIdeal secondIdeal).prices (pair b oneBid) false : EReal) =
          price₂ (f b) := by
  rintro ⟨f,q,price₂,mono,agree⟩
  have mass (b : Bid) : (q (f b)).val 1 = allocation (3/4) (1/4) b 1 :=
    (congrArg (fun law : Law => law.val 1) (agree b).1).symm
  have price (b : Bid) : (payment (1/4) (3/4) 1 b : EReal) = price₂ (f b) :=
    (agree b).2
  let N : Mechanism := ⟨fun s _ => (q s).val 1,fun _ _ => 0,fun _ _ => 0⟩
  have order : MonotoneAllocation (3/4) (1/4) N := by
    constructor
    · intro s t _ h
      exact (robust_iff_mass firstIdeal _ _).mp (mono s t h)
    · intro _ _ _ _
      exact prefer_refl _ _
  apply disjoint_intervals_obstruction (fun x => (f (lowBid x) : ℝ)) (fun x => (f (highBid x) : ℝ))
  · intro x same
    have labels : f (lowBid x) = f (highBid x) := Subtype.ext same
    have equal := (price (lowBid x)).trans ((congrArg price₂ labels).trans (price (highBid x)).symm)
    have finite := congrArg EReal.toReal equal
    simp only [EReal.toReal_coe] at finite
    have hi : 1 < x.val⁻¹ := one_lt_inv_iff₀.mpr x.property
    have denominators : 1 + x.val < 1 + x.val⁻¹ := by linarith [x.property.2.trans hi]
    have strict : payment (1/4) (3/4) 1 x.val⁻¹ < payment (1/4) (3/4) 1 x.val := by
      apply div_lt_div_of_pos_left ?_ ?_ denominators
      · norm_num [score]
      · linarith [x.property.1]
    exact strict.ne finite.symm
  · intro x y hxy
    exact (reciprocal_labels_separated (c := oneBid) (target := oneBid)
      (by norm_num) order mass hxy).le

/-- Zero and one each have exactly one preimage. -/
theorem boundary_fibers (b : Bid) :
    (foldBid b = zeroBid ↔ b = zeroBid) ∧ (foldBid b = oneBid ↔ b = oneBid) := by
  constructor
  · rw [fold_fiber (t := zeroBid) (by norm_num [zeroBid])]
    constructor
    · rintro (same | ⟨above,eq⟩)
      · exact same
      · norm_num [zeroBid] at eq
        linarith
    · exact Or.inl
  · rw [fold_fiber (t := oneBid) (by norm_num [oneBid])]
    constructor
    · rintro (same | ⟨above,eq⟩)
      · exact same
      · norm_num [oneBid] at eq
        linarith
    · exact Or.inl

/-- This equality includes both boundary reports, in either coordinate,
and also proves the full-vector assertion at all interior reports. -/
theorem capped_outcome_and_prices {k : ℝ → ℝ}
    (symmetry : ∀ x ∈ Ioo 0 1, k x = k x⁻¹) (p r : Law) (v : Reports) :
    let w : Reports := fun i => capBid (foldBid (v i))
    (rateAuction k p r).outcome v = (rateAuction k p r).outcome w ∧
    (rateAuction k p r).prices v = (rateAuction k p r).prices w := by
  obtain ⟨cap₁,score₁,rate₁⟩ := fold_preserves symmetry (v true)
  obtain ⟨cap₂,score₂,rate₂⟩ := fold_preserves symmetry (v false)
  constructor
  · apply stdSimplexHomeomorphUnitInterval.injective
    apply Subtype.ext
    change allocation _ _ _ _ = allocation _ _ (capBid (foldBid (v true))) (capBid (foldBid (v false)))
    simp only [cap₁,cap₂,allocation,mix,share,score₁,score₂]
  · funext i
    cases i <;> simp [rateAuction,realize,priced,cap₁,cap₂,score₁,score₂,rate₁,rate₂]

/-- A positive value at zero can be chosen independently of the continuous
rate on the open half-line. -/
theorem arbitrary_endpoint_rate (a : ℝ) (ha : 0 < a) :
    HasRepresentation (fun t : ℝ => if t = 0 then a else 1) := by
  let k : ℝ → ℝ := fun t => if t = 0 then a else 1
  have pos (t : ℝ) (_ : 0 ≤ t) : 0 < k t := by
    by_cases h : t = 0 <;> simp [k,h,ha]
  have cont : ContinuousOn k (Ioi 0) := (continuousOn_const :
    ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0)).congr (fun t ht => by
      have ht' : 0 < t := ht
      simp [k,ht'.ne'])
  apply (rate_criterion pos cont).mpr
  intro x hx
  simp [k,hx.1.ne',inv_ne_zero hx.1.ne']

/-- A rate originally specified only on admissible bids, with positive
values, has an extension agreeing at every such bid. This recovers the
manuscript's domain and codomain directly from the real-valued criterion. -/
theorem subtype_rate_criterion (k : Bid → Ioi (0 : ℝ))
    (hc : ContinuousOn k {b : Bid | 0 < (b : ℝ)}) :
    ∃ K : ℝ → ℝ, (∀ b : Bid, K b = (k b : ℝ)) ∧
      (HasRepresentation K ↔ ∀ x : Slice, k (lowBid x) = k (highBid x)) := by
  let clip (t : ℝ) : Bid := ⟨max t 0, le_max_right _ _⟩
  let K (t : ℝ) : ℝ := k (clip t)
  have agrees (b : Bid) : K b = (k b : ℝ) := by
    have h : clip b = b := Subtype.ext (max_eq_left b.property)
    exact congrArg (fun u : Bid => (k u : ℝ)) h
  have clip_cont : Continuous clip :=
    (continuous_id.max continuous_const).subtype_mk (fun t => le_max_right t 0)
  have cont : ContinuousOn K (Ioi 0) :=
    (continuous_subtype_val.comp_continuousOn hc).comp clip_cont.continuousOn
      (fun t ht => lt_of_lt_of_le (show 0 < t from ht) (le_max_left t 0))
  refine ⟨K,agrees,?_⟩
  rw [rate_criterion (k := K) (fun t _ => (k (clip t)).property) cont]
  constructor
  · intro symm x
    have h := symm x.val x.property
    change K (lowBid x) = K (highBid x) at h
    exact Subtype.ext (by simpa only [agrees] using h)
  · intro symm t ht
    let x : Slice := ⟨t,ht⟩
    change K (lowBid x) = K (highBid x)
    rw [agrees,agrees]
    exact congrArg Subtype.val (symm x)

/-- The two examples on page three have opposite outcomes, even with
extended-real prices allowed in the negative example. -/
theorem example_rates :
    HasRepresentation (fun _ : ℝ => 1) ∧
    ¬ HasExtendedRepresentation (fun t : ℝ => (1+t)⁻¹) := by
  constructor
  · exact (rate_criterion (k := fun _ : ℝ => 1) (fun _ _ => zero_lt_one) continuousOn_const).mpr
      (fun _ _ => rfl)
  · intro has
    have pos (t : ℝ) (ht : 0 ≤ t) : 0 < (1+t)⁻¹ := by positivity
    have cont : ContinuousOn (fun t : ℝ => (1+t)⁻¹) (Ioi 0) := by
      apply (continuous_const.add continuous_id).continuousOn.inv₀
      intro t ht
      exact ne_of_gt (by linarith [mem_Ioi.mp ht] : 0 < 1+t)
    have witness := (rate_criterion_extended pos cont).mp has (1/2) (by constructor <;> norm_num)
    norm_num at witness

end TokenAuction.AdditionalChecks
