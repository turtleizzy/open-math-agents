import RadialQuadraticPlaneSwitch
import Mathlib.Tactic

/-! A plane condition that converts an actual prime-denominator mark on
the prescribed level into an integer triple. -/
namespace ThreeCubesResearch.RadialIntegralPrimeDeletion

private theorem scale_level (p i j A B C x y s : ℤ)
    (shape : p^6+4*i^3=1+4*j^3)
    (hs : A+B=p^3*s) (hw : A-B=x-y) (hc : C=p*i*s) (hout : x+y=s) :
    A^3+B^3+C^3=p^3*(x^3+y^3+(j*s)^3) := by
  have e : 4*(A^3+B^3+C^3)=4*p^3*(x^3+y^3+(j*s)^3) := by
    calc
      4*(A^3+B^3+C^3)=(A+B)^3+3*(A+B)*(A-B)^2+4*C^3 := by ring
      _ = (p^3*s)^3+3*(p^3*s)*(x-y)^2+4*(p*i*s)^3 := by rw [hs,hw,hc]
      _ = p^3*((1+4*j^3)*s^3+3*s*(x-y)^2) := by
        linear_combination p^3*s^3*shape
      _ = 4*p^3*(x^3+y^3+(j*s)^3) := by rw [←hout]; ring
  linarith

theorem terminal {p i j n A B C : ℤ} (hp : Prime p) (ho : Odd p)
    (hi : IsCoprime p i) (shape : p^6+4*i^3=1+4*j^3)
    (plane : p^2*C=i*(A+B)) (level : A^3+B^3+C^3=n*p^3) :
    ∃ x y : ℤ, x^3+y^3+(j*(x+y))^3=n ∧
      A+B=p^3*(x+y) ∧ A-B=x-y ∧ C=p*i*(x+y) := by
  obtain ⟨r,hr⟩ : p ∣ A+B :=
    hi.dvd_of_dvd_mul_left ⟨p*C, by rw [←plane]; ring⟩
  have hcube : p ∣ C^3 := by
    refine ⟨n*p^2-r*(A^2-A*B+B^2),?_⟩
    linear_combination level-(A^2-A*B+B^2)*hr
  obtain ⟨g,hg⟩ := hp.dvd_of_dvd_pow hcube
  obtain ⟨s,hs⟩ : p^3 ∣ A+B :=
    (show IsCoprime (p^3) i from hi.pow_left).dvd_of_dvd_mul_left ⟨g, by rw [←plane,hg]; ring⟩
  have hc : C=p*i*s := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    rw [plane,hs]
    ring
  obtain ⟨k,hk⟩ := (show Odd (p^3) from ho.pow)
  let x:=A-k*s
  let y:=B-k*s
  have hout : x+y=s := by dsimp [x,y]; linear_combination hs+s*hk
  have hw : A-B=x-y := by dsimp [x,y]; ring
  refine ⟨x,y,?_,hout ▸ hs,hw,hout ▸ hc⟩
  have eq := scale_level p i j A B C x y s shape hs hw hc hout
  rw [level, mul_comm n] at eq
  have h := mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero) eq
  simpa [hout] using h.symm

theorem exact_pair_iff {p i j n : ℤ} (hp : Prime p) (ho : Odd p)
    (hi : IsCoprime p i) (shape : p^6+4*i^3=1+4*j^3) :
    (∃ A B C : ℤ, p^2*C=i*(A+B) ∧ A^3+B^3+C^3=n*p^3 ∧ ¬p∣A-B) ↔
    ∃ x y : ℤ, x^3+y^3+(j*(x+y))^3=n ∧ ¬p∣x-y := by
  constructor
  · rintro ⟨A,B,C,hp0,hn,hnd⟩
    obtain ⟨x,y,he,_,hw,_⟩ := terminal hp ho hi shape hp0 hn
    exact ⟨x,y,he,hw ▸ hnd⟩
  · rintro ⟨x,y,hn,hnd⟩
    obtain ⟨k,hk⟩ := (show Odd (p^3) from ho.pow)
    let s:=x+y
    let A:=x+k*s
    let B:=y+k*s
    have hs : A+B=p^3*s := by dsimp [A,B,s]; linear_combination -(x+y)*hk
    have hw : A-B=x-y := by dsimp [A,B]; ring
    have eq := scale_level p i j A B (p*i*s) x y s shape hs hw rfl rfl
    exact ⟨A,B,p*i*s,by rw [hs]; ring,by simpa [s,hn,mul_comm] using eq,hw ▸ hnd⟩

end ThreeCubesResearch.RadialIntegralPrimeDeletion

#print axioms ThreeCubesResearch.RadialIntegralPrimeDeletion.terminal
#print axioms ThreeCubesResearch.RadialIntegralPrimeDeletion.exact_pair_iff
