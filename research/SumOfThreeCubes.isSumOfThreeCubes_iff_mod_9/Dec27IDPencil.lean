import Dec27IDPencilBound

/-! Algebraic core of the pencil argument. The construction and summation of
the rational differentials are on paper in Dec27IDPencil.md. -/
namespace ThreeCubesResearch.ID.Pencil

def model (w h T d : ℚ) :=
  9*(1+T*w)*(w^2+3*w-h^2)+27*w-w^3+3*w*h^2+d*h^3

theorem expand (w h T d : ℚ) :
    let D := 1+T*w
    let U := D-w/3
    U^3-U*h^2/3+d*h^3/27-(D^3-w*(D^2+D+1))=model w h T d/27 := by
  unfold model
  ring

theorem plane (w h T d : ℚ) (hw : w≠0) :
    let R := h/w
    let M := 1-R^2+3/w
    model w h T d=(6*M^2+9*(T-1+R^2)*M+Quartic d R)*w^3 := by
  dsimp [model, Quartic]
  field_simp
  ring

private theorem seven (r : ℚ) (h : 6*r^4+3*r^3-3*r^2+2=0) : False := by
  have hq : 6*r.num^4+3*r.num^3*(r.den:ℤ)-3*r.num^2*(r.den:ℤ)^2+2*(r.den:ℤ)^4=0 := by
    apply Rat.intCast_inj.mp
    push_cast
    rw [←Rat.mul_den_eq_num]
    linear_combination (r.den:ℚ)^4*h
  have h₁ := congrArg (fun x : ℤ => (x:ZMod 7)) hq
  push_cast at h₁
  have h₂ : ∀ a b : ZMod 7, 6*a^4+3*a^3*b-3*a^2*b^2+2*b^4=0 → a=0 ∧ b=0 :=
    by decide +kernel
  obtain ⟨h₃,h₄⟩ := h₂ _ _ h₁
  obtain ⟨a,b,h₅⟩ := r.isCoprime_num_den
  have h₆ := congrArg (fun x : ℤ => (x:ZMod 7)) h₅
  push_cast at h₆
  rw [h₃,h₄,mul_zero,mul_zero,zero_add] at h₆
  exact (by decide : (0:ZMod 7)≠1) h₆

theorem degreeOne {r d e : ℚ} (h : Quartic d r=0)
    (he : e^2=1) (hd : d=3*(e+r)) : False := by
  unfold Quartic at h
  rw [hd] at h
  apply seven (e*r)
  linear_combination h+(6*r^4*(e^2+1)+3*e*r^3-3*r^2)*he

theorem residueContradiction {r d : ℚ} {e f b k ε : ℤ}
    (hd : 2 < |d|) (h : Quartic d r=0) (hs : ε^2=1)
    (ht : 4*b+k=2*(e+f)-1)
    (h₁ : ε+(b:ℚ)*(-d/3)+k*r+(2*(e:ℚ)-f)*d/3=0)
    (h₂ : 2*(ε:ℚ)/3-d/6+b*(-d^3/27-d)+k*r^3+4*e*d/3+f*d*(d^2-9)/27=0) :
    False := by
  have ht' : 4*(b:ℚ)+k=2*((e:ℚ)+f)-1 := by exact_mod_cast ht
  apply noEquations hd (r:=r) (b:=b-f) (k:=k) (e:=ε)
  refine ⟨h,hs,?_,?_⟩ <;> push_cast
  · linear_combination h₁+d/3*ht'
  · linear_combination h₂+2*d/3*ht'

#print axioms expand
#print axioms plane
#print axioms degreeOne
#print axioms residueContradiction
end ThreeCubesResearch.ID.Pencil
