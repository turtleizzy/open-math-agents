import Dec27IDGeneralRational

/-! Clearing a prime difference of abscissas by choosing a sign in a
pair-sum section. -/
namespace ThreeCubesResearch.ID.Secant

variable {n d U V E F m T : ℤ}

theorem ordinate_odd (hd : Odd d) (hT : Odd T)
    (he : 4*U^3-d*E^2=27*T^6*(4*n+d^3)) : Odd E := by
  have hp : Odd (4*n+d^3) := Int.odd_iff.mpr (by
    have h := Int.odd_iff.mp (show Odd (d^3) from hd.pow)
    omega)
  have hr := Int.odd_iff.mp (((show Odd (27:ℤ) from ⟨13,rfl⟩).mul
    (show Odd (T^6) from hT.pow)).mul hp)
  apply Int.odd_iff.mpr
  by_contra h
  obtain ⟨k,hk⟩ := show 2∣E by omega
  have hh : 2∣4*U^3-d*E^2 := ⟨2*U^3-2*d*k^2,by rw [hk];ring⟩
  omega

theorem prime (hm : U-V=m) (hp : Prime m) (hd : IsCoprime m d)
    (hE : Odd E) (hF : Odd F) (he : 4*U^3-d*E^2=4*V^3-d*F^2) :
    ∃ r s : ℤ, E=s+m*r ∧ (F=s-m*r ∨ -F=s-m*r) ∧ d*r*s=U^2+U*V+V^2 := by
  obtain ⟨a,ha⟩ := hE
  obtain ⟨b,hb⟩ := hF
  let x := a-b
  let y := a+b+1
  have hx : E=x+y := by unfold x y;omega
  have hy : F=y-x := by unfold x y;omega
  have hn : d*(x*y)=m*(U^2+U*V+V^2) := by
    rw [hx,hy] at he
    rw [←hm]
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination -he
  rcases hp.dvd_or_dvd (hd.dvd_of_dvd_mul_left ⟨_,hn⟩) with ⟨r,hr⟩|⟨r,hr⟩
  · refine ⟨r,y,by rw [hx,hr,add_comm],Or.inl (by rw [hy,hr]),?_⟩
    rw [hr] at hn
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination hn
  · refine ⟨r,x,by rw [hx,hr],Or.inr (by rw [hy,hr];ring),?_⟩
    rw [hr] at hn
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination hn

#print axioms ordinate_odd
#print axioms prime

end ThreeCubesResearch.ID.Secant
