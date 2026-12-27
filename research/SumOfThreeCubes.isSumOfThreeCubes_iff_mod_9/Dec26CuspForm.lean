import Dec26CuspLift

/-! Factor the residual s³−4n in a way which controls every prime at once. -/
namespace ThreeCubesResearch.CuspIndex

variable {n s d z F G c q k h : ℤ}

def form (s F c q k h : ℤ) : ℤ :=
  c*q*(2*h-3*c*k)+F*(3*c^2*k^2-h^2)-12*s*F^2*k^3

theorem form_eq (e : c^2=12*s*q) :
    (c*q-F*h)^2+12*s*(F*k-q)^3 = -F*form s F c q k h := by
  unfold form
  linear_combination (q^2-3*F*q*k+3*F^2*k^2)*e

theorem pell (e : c^2=12*s*q) (eq : form s F c q k h=3*s*G) :
    (24*s*k^3*F-3*c^2*k^2+h^2)^2-(h-c*k)^3*(h+3*c*k) =
      -144*s^2*k^3*G := by
  unfold form at eq
  linear_combination -48*s*k^3*eq - 4*c*k^3*(2*h-3*c*k)*e

theorem factor (hs : s≠0) (hsn : s^3≠4*n)
    (he : s^3+3*s*d^2+4*z^3=4*n) :
    ∃ F G c q k h : ℤ,
      F*G=s^3-4*n ∧ G ∣ 4*F^2 ∧ G ∣ 4*q^2 ∧ c^2=12*s*q ∧
      z=F*k-q ∧ 3*s*d=c*q-F*h ∧ form s F c q k h=3*s*G := by
  obtain ⟨c,f,g,eg,hb,ha,hf,hc,_,ht,hm⟩ := lift (36*s^2*d) (-12*s*z)
  have hf' : 12*s ∣ f := ht _ ⟨3*s*d,by ring⟩ ⟨-z,by ring⟩
  have hg' : 36*s^2 ∣ -g := by
    rw [dvd_neg,show 36*s^2=(6*s)^2 by ring]
    exact hm _ ⟨6*s*d,by ring⟩ ⟨-2*z,by ring⟩ ⟨d,by ring⟩
  obtain ⟨F,rfl⟩ := hf'
  obtain ⟨G,hg⟩ := hg'
  have hg1 : g= -(36*s^2*G) := by omega
  subst g
  have hfg : F*G=s^3-4*n := by
    apply mul_left_cancel₀ (show -432*s^3≠0 by positivity)
    linear_combination eg + 432*s^3*he
  have hF : F≠0 := by
    intro h
    rw [h,zero_mul] at hfg
    exact hsn (by omega)
  obtain ⟨k,hk⟩ := hb
  obtain ⟨h,hh⟩ := ha
  let q := F*k-z
  have e : c^2=12*s*q := by unfold q; linear_combination hk
  have hd : 3*s*d=c*q-F*h := by
    apply mul_left_cancel₀ (show 12*s≠0 by positivity)
    linear_combination -hh+c*e
  refine ⟨F,G,c,q,k,h,hfg,?_,?_,e,by unfold q; ring,hd,?_⟩
  · obtain ⟨l,hl⟩ := hf
    refine ⟨-l,?_⟩
    apply mul_left_cancel₀ (show 36*s^2≠0 by positivity)
    linear_combination hl
  · obtain ⟨l,hl⟩ := hc
    refine ⟨-l,?_⟩
    apply mul_left_cancel₀ (show 36*s^2≠0 by positivity)
    linear_combination hl-(c^2+12*s*q)*e
  · have hu := form_eq (F:=F) (k:=k) (h:=h) e
    rw [←hd,show F*k-q=z by unfold q; ring] at hu
    apply mul_left_cancel₀ hF
    linear_combination hu-3*s*he-3*s*hfg

#print axioms form_eq
#print axioms pell
#print axioms factor

end ThreeCubesResearch.CuspIndex
