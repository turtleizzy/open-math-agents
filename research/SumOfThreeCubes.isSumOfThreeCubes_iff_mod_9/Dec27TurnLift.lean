import Dec27StepPair
import ResidualPadic

/-! Lifting simultaneous cube equations with control of the Eisenstein norm. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open PairSumFibers Polynomial

variable {p : ℕ} [Fact p.Prime] {A B : ℤ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-268854.lean#L64-L69 (via LTS Wiki)
theorem unit_of_res {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hx
  apply h
  have h1 : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal x).2 hx
  rw [← PadicInt.ker_toZMod] at h1
  exact h1

def Coupled (p : ℕ) [Fact p.Prime] (A B c : ℤ) : Prop :=
  ∃ W F G Q : ℤ_[p], IsUnit W ∧ IsUnit Q ∧ W^3+F^3=A ∧ W^3+G^3=B ∧
    F^2+F*G+G^2=c*Q

theorem cubic_lift (hp : p≠3) (A : ℤ) {x : ZMod p} (hx : x≠0) (he : x^3=A) :
    ∃ X : ℤ_[p], X^3=A ∧ PadicInt.toZMod X=x := by
  have hn : (3:ZMod p)≠0 := by
    simpa using ResidualPadic.prime_ne_zero (p:=p) (q:=3) (by decide) hp
  let f : ℤ[X] := X^3-C A
  have h : f.derivative.eval (x.val:ℤ)=3*(x.val:ℤ)^2 := by
    simp [f]
  obtain ⟨t,ht,hr⟩ := hensel_simple (p:=p) f x.val
    (by simp [f,he]) (by rw [h];simpa using mul_ne_zero hn (pow_ne_zero 2 hx))
  exact ⟨t,sub_eq_zero.mp (by simpa [f] using ht),by simpa using hr⟩

def Joint (a b : ZMod p) := ∃ w f g : ZMod p, w≠0 ∧ g≠0 ∧ w^3+f^3=a ∧ w^3+g^3=b

theorem coupled_lift (hp : p≠3) (h : Joint (A:ZMod p) (B:ZMod p)) : Coupled p A B 1 := by
  obtain ⟨w,f,g,hw,hg,ha,hb⟩ := h
  have hh : ∃ y : ZMod p, y≠0 ∧ w^3+y^3=B ∧ f^2+f*y+y^2≠0 := by
    by_cases e : (A:ZMod p)=B
    · have hf : f≠0 := by
        intro h0
        apply pow_ne_zero 3 hg
        rw [h0] at ha
        linear_combination hb-ha-e
      have hn : (3:ZMod p)≠0 := by
        simpa using ResidualPadic.prime_ne_zero (p:=p) (q:=3) (by decide) hp
      exact ⟨f,hf,ha.trans e,by
        rw [show f^2+f*f+f^2=3*f^2 by ring]
        exact mul_ne_zero hn (pow_ne_zero 2 hf)⟩
    · exact ⟨g,hg,hb,fun hz => e (by linear_combination hb-ha+(f-g)*hz)⟩
  obtain ⟨y,ny,hy,hj⟩ := hh
  let F : ℤ := f.val
  have hf : (F:ZMod p)=f := by simp [F]
  obtain ⟨W,eW,rW⟩ := cubic_lift hp (A-F^3) hw (by push_cast;rw [hf];linear_combination ha)
  obtain ⟨G,eG,rG⟩ := cubic_lift hp (B-A+F^3) ny (by push_cast;rw [hf];linear_combination hy-ha)
  push_cast at eW eG
  refine ⟨W,F,G,(F:ℤ_[p])^2+F*G+G^2,unit_of_res (by rwa [rW]),unit_of_res ?_,?_,?_,?_⟩
  · simpa [rG,hf] using hj
  · linear_combination eW
  · linear_combination eW+eG
  · rw [Int.cast_one,one_mul]

theorem coupled_large (hp : 3000012<p) (A B : ℤ) : Coupled p A B 1 := by
  obtain ⟨w,f,g,hw,_,hg,h1,h2⟩ := CubicStep.pair hp (A:ZMod p) B
  exact coupled_lift (by omega) ⟨w,f,g,hw,hg,h1,h2⟩

#print axioms coupled_large
end ThreeCubesResearch.ReciprocalPlane.Turn
