import Dec26InertPatch

/-! A residue condition forcing a nontrivial cubic value. The condition
is invariant under projective scaling by any unit at the tested prime. -/
namespace ThreeCubesResearch.CubicPatch
open EisensteinResidual QuadraticAlgebra CubicJacobi CubicPower CubicLocal TripleReciprocity

def mode (n : ℤ) : ℕ := if Hard n then 1 else 0
def frame (n a b : ℤ) : Eis := if Hard n then factor a b else plain a b
def axis (n a b : ℤ) := if Hard n then a-b else b
def rest (n a b : ℤ) := if Hard n then a+b else b

theorem frame_norm (n a b : ℤ) : (frame n a b).norm=a^2-a*b+b^2 := by
  unfold frame
  split <;> first | exact norm_factor a b | exact norm_plain a b

theorem frame_im (n a b : ℤ) : (frame n a b).im=axis n a b := by
  unfold frame axis
  split <;> rfl

theorem frame_eq (n a b : ℤ) : frame n a b=root^(mode n)*plain a b := by
  unfold frame mode
  split <;> ext <;> simp [factor,plain,root,sub_eq_add_neg]

variable {p k : ℕ} {x y : ZMod p} {n a b : ℤ} {K : Type} [Field K]

theorem Detect.scale (d : Detect p k x y) {t : ZMod p} (nt : t≠0) [Fact p.Prime] :
    Detect p k (t*x) (t*y) := by
  obtain ⟨F,H,g,w,h3,hw,he⟩ := d
  refine ⟨F,H,g,w,h3,hw,?_⟩
  rw [map_mul,map_mul,show g t*g x+w*(g t*g y)=g t*(g x+w*g y) by ring,
    show g t*g x+w^2*(g t*g y)=g t*(g x+w^2*g y) by ring,mul_left_comm (w^k) (g t),
    mul_left_comm ((w^2)^k) (g t),mul_pow (g t),mul_pow (g t)]
  exact fun h => he (mul_left_cancel₀ (pow_ne_zero _ ((map_ne_zero_iff g g.injective).mpr nt)) h)

lemma lift_root {w : K} (h : w^3=1) (ne : w≠1) :
    ∃ f : Eis →+* K, f root=w := by
  have e : w*w=(-1:ℤ) • (1:K)+(-1:ℤ) • w := by
    simpa only [zsmul_eq_mul,Int.cast_neg,Int.cast_one,mul_one] using CubicFrobenius.third h ne
  refine ⟨(QuadraticAlgebra.lift ⟨w,e⟩ : Eis →ₐ[ℤ] K).toRingHom,?_⟩
  change (0:ℤ) • (1:K)+(1:ℤ) • w=w
  simp

lemma power_image (g : ZMod p →+* K) {w : K} (h : w^3=1) (ne : w≠1)
    {e : ℕ} (hd : (p:ℤ)∣((frame n a b)^e).im) :
    (w^(mode n)*(g (a:ZMod p)+w*g (b:ZMod p)))^e = (((frame n a b)^e).re:K) := by
  obtain ⟨f,hf⟩ := lift_root h ne
  let C := (frame n a b)^e
  have hi : (C.im:K)=0 := by
    rw [←map_intCast g,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd,map_zero]
  have he : f C=(C.re:K) := by rw [InertSymbol.image f,hi,zero_mul,add_zero]
  unfold C at he
  rw [map_pow,frame_eq n a b,map_mul,map_pow,hf,InertSymbol.image f (plain a b),hf] at he
  rw [map_intCast,map_intCast,mul_comm w (b:K)]
  rw [frame_eq]
  exact he

theorem Detect.nonzero (d : Detect p (mode n) (a:ZMod p) (b:ZMod p)) :
    ¬(p:ℤ)∣((frame n a b)^(exponentAt p)).im := by
  obtain ⟨F,H,g,w,h3,hw,he⟩ := d
  have ne : w^2≠1 := by
    intro h
    apply hw
    rw [show (3:ℕ)=2+1 from rfl,pow_succ,h,one_mul] at h3
    exact h3
  intro dv
  exact he ((power_image g h3 hw dv).trans
    (power_image g (w:=w^2) (by rw [←pow_mul,mul_comm,pow_mul,h3,one_pow]) ne dv).symm)

lemma Detect.ne_one (hp : p.Prime) (ne : p≠3)
    (d : Detect p (mode n) (a:ZMod p) (b:ZMod p))
    (hn : ¬(p:ℤ)∣(frame n a b).norm)
    {A : Eis} (v : Value p (frame n a b) A) : A≠1 := by
  intro e
  have h := digit_value hp hn v
  rw [e,im_one,digit,if_neg ne] at h
  have nz := d.nonzero
  unfold pick at h
  split_ifs at h <;> contradiction

#print axioms Detect.nonzero
#print axioms Detect.ne_one
end ThreeCubesResearch.CubicPatch
