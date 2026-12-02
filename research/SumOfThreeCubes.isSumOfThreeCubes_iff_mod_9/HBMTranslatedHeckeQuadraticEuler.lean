import HBMTranslatedHeckeEulerTwoPoint

/-! The Landau--Page four-character Euler product is decreasing along
the real half-line for every pair of real ideal characters. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeQuadraticEuler
open Complex NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity
  HBMTranslatedHeckePhase
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def signed (a u v : ℝ) := ((1-a)*(1-u*a)*(1-v*a)*(1-u*v*a))⁻¹

theorem mono {a b u v : ℝ} (a0 : 0≤a) (ab : a≤b) (bl : b<1)
    (su : u=1 ∨ u= -1) (sv : v=1 ∨ v= -1) : signed a u v ≤ signed b u v := by
  have lone (x : ℝ) : signed x 1 1=((1-x)^4)⁻¹ := by unfold signed;congr 1;ring
  have mixed (x : ℝ) :
      signed x (-1) 1=((1-x^2)^2)⁻¹ ∧ signed x 1 (-1)=((1-x^2)^2)⁻¹ ∧
        signed x (-1) (-1)=((1-x^2)^2)⁻¹ := by
    unfold signed;refine ⟨?_,?_,?_⟩ <;> apply congrArg Inv.inv <;> ring
  have h : ((1-a^2)^2)⁻¹≤((1-b^2)^2)⁻¹ := by
    apply inv_anti₀ (by have:=mul_pos (sub_pos.2 bl) (show 0<1+b by linarith);nlinarith [sq_nonneg b])
    apply pow_le_pow_left₀ (by nlinarith [mul_nonneg (sub_nonneg.2 bl.le) (show 0≤1+b by linarith)])
    nlinarith [mul_nonneg (sub_nonneg.2 ab) (by linarith : 0≤b+a)]
  rcases su with rfl|rfl <;> rcases sv with rfl|rfl
  · rw [lone,lone];apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · simpa only [(mixed _).2.1] using h
  · simpa only [(mixed _).1] using h
  · simpa only [(mixed _).2.2] using h

abbrev Char (K : Type*) [Field K] [NumberField K] := (FractionalIdeal (𝓞 K)⁰ K)ˣ→*HBMTranslatedHeckeUnitTwist.Phase

def term (Q : Ideal (𝓞 K)) (ν : Char K) (x : ℝ) (P : PrimeIdeals K) :=
  ‖(1-localTerm (imprimitive Q ν) x P)⁻¹‖
def quartet (Q : Ideal (𝓞 K)) (u v : Char K) (x : ℝ) :=
  ‖productValue (imprimitive Q 1) x‖*‖productValue (imprimitive Q u) x‖*
  ‖productValue (imprimitive Q v) x‖*‖productValue (imprimitive Q (u*v)) x‖
def localFour (Q : Ideal (𝓞 K)) (u v : Char K) (x : ℝ) (P : PrimeIdeals K) :=
  term Q 1 x P*term Q u x P*term Q v x P*term Q (u*v) x P

theorem product (Q : Ideal (𝓞 K)) (u v : Char K) {x : ℝ} (xp : 1<x) :
    HasProd (localFour Q u v x) (quartet Q u v x) := by
  have h (ν : Char K) : HasProd (term Q ν x) ‖productValue (imprimitive Q ν) x‖ :=
    (euler _ (omitted_norm Q ν) xp).1.multipliable.hasProd.norm
  exact (((h 1).mul (h u)).mul (h v)).mul (h (u*v))

theorem sign_value (Q : Ideal (𝓞 K)) (u : Char K) (uq : u^2=1) (P : PrimeIdeals K)
    (good : P.val.val⊔Q=⊤) :
    ∃ r : ℝ,(r=1 ∨ r= -1) ∧ imprimitive Q u P=(r:ℂ) := by
  let z:=imprimitive Q u P
  have z2 : z^2=1 := by
    have h : imprimitive Q (u^2) P=z^2 := by simp [z,imprimitive,good,MonoidHom.pow_apply]
    simpa [uq,imprimitive,good] using h.symm
  rcases sq_eq_one_iff.1 z2 with h|h
  · exact ⟨1,Or.inl rfl,by simpa using h⟩
  · exact ⟨-1,Or.inr rfl,by simpa using h⟩

theorem local_anti (Q : Ideal (𝓞 K)) (u v : Char K) (uq : u^2=1) (vq : v^2=1)
    {x y : ℝ} (xl : 1<x) (xy : x≤y) (P : PrimeIdeals K) : localFour Q u v y P≤localFour Q u v x P := by
  by_cases good : P.val.val⊔Q=⊤
  swap
  · simp [localFour,term,localTerm,imprimitive,good]
  obtain ⟨r,r1,hr⟩ := sign_value Q u uq P good
  obtain ⟨s,s1,hs⟩ := sign_value Q v vq P good
  have hm : imprimitive Q (u*v) P=(r*s:ℝ) := by
    rw [ofReal_mul,←hr,←hs];simp [imprimitive,good,MonoidHom.mul_apply]
  have ho : imprimitive Q 1 P=((1:ℝ):ℂ) := by simp [imprimitive,good]
  let n:=norm K P.val
  have n1 : (1:ℝ)<n := by exact_mod_cast norm_gt_one P
  let a (z : ℝ):=(n:ℝ)^(-z)
  have ap (z : ℝ) : 0≤a z := Real.rpow_nonneg n.cast_nonneg _
  have a1 (z : ℝ) (zp : 1<z) : a z<1 := by
    dsimp [a];rw [←Real.rpow_zero (n:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt n1 (by linarith)
  have val (z : ℝ) (zp : 1<z) (ν : Char K) (w : ℝ) (w1 : w≤1) (he : imprimitive Q ν P=(w:ℂ)) :
      term Q ν z P=(1-w*a z)⁻¹ := by
    have ca : ((a z:ℝ):ℂ)=(n:ℂ)^(-(z:ℂ)) := by dsimp only [a];rw [ofReal_cpow n.cast_nonneg,ofReal_natCast,ofReal_neg]
    dsimp only [term,localTerm];rw [he,←ca,←ofReal_mul,←ofReal_one,←ofReal_sub,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [a1 z zp,mul_le_of_le_one_left (ap z) w1])]
  have id (z : ℝ) (zp : 1<z) : localFour Q u v z P=signed (a z) r s := by
    have r0 : r≤1 := by rcases r1 with h|h <;> rw [h] <;> norm_num
    have s0 : s≤1 := by rcases s1 with h|h <;> rw [h] <;> norm_num
    have rs : r*s≤1 := by rcases r1 with h|h <;> rcases s1 with k|k <;> rw [h,k] <;> norm_num
    rw [localFour,val z zp _ 1 le_rfl ho,val z zp _ r r0 hr,val z zp _ s s0 hs,val z zp _ (r*s) rs hm]
    simp [signed,mul_inv_rev,one_mul,mul_comm,mul_assoc]
  rw [id y (xl.trans_le xy),id x xl]
  exact mono (ap y) (Real.rpow_le_rpow_of_exponent_le n1.le (neg_le_neg xy)) (a1 x xl) r1 s1

theorem comparison (Q : Ideal (𝓞 K)) (u v : Char K) (uq : u^2=1) (vq : v^2=1)
    {x y : ℝ} (xl : 1<x) (xy : x≤y) : quartet Q u v y≤quartet Q u v x := by
  apply le_of_tendsto_of_tendsto' (product Q u v (xl.trans_le xy)) (product Q u v xl)
  intro F
  apply Finset.prod_le_prod (fun i _ => by unfold localFour term;positivity)
  exact fun i _ => local_anti Q u v uq vq xl xy i

#print axioms comparison
end ThreeCubesResearch.HBMTranslatedHeckeQuadraticEuler
