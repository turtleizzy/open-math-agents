import Dec30NXFGrid

/-! Two high multiples of the level turn the degree forty-two identity into integral points with prescribed residues. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.High
open Degree42

variable {t n l p f g : ℤ}

theorem coeffs (h : 9 ∣ t) : 9 ∣ P t-1 ∧ 243 ∣ Q t := by
  obtain ⟨q,e⟩ := h
  let u : ℤ :=
    -5093 + 12195*t - 21756*t^2 + 30780*t^3 - 35607*t^4
     + 34430*t^5 - 28231*t^6 + 19755*t^7 - 11842*t^8 + 6068*t^9 - 2637*t^10
     + 960*t^11 - 285*t^12 + 66*t^13 - 11*t^14 + t^15
  let v : ℤ :=
    -65852 + 126128*t - 198962*t^2 + 264057*t^3 - 299340*t^4
     + 293127*t^5 - 249811*t^6 + 186175*t^7 - 121606*t^8 + 69581*t^9 - 34772*t^10
     + 15077*t^11 - 5610*t^12 + 1761*t^13 - 453*t^14 + 91*t^15 - 13*t^16
     + t^17
  have i : P t=1459+t*u := by unfold u P;ring
  have j : Q t=243*(8-36*t+113*t^2)+t^3*v := by unfold v Q;ring
  exact ⟨⟨162+q*u,by linear_combination i+u*e⟩,
    ⟨8-36*t+113*t^2+3*q^3*v,by rw [j,e];ring⟩⟩

structure Frame (n l p f g : ℤ) : Prop where
  cp : IsCoprime 3 n
  cl : IsCoprime l n
  lp : 1≤l
  pp : 3≤p
  degree : l^4*p=243
  branch : 9 ∣ l*p
  Fval : F (l*p*n)=l*p*f
  Gval : G (l*p*n)=243*g
  f9 : 9 ∣ f-1
  g9 : 9 ∣ -g-1
  fn : n ∣ -f-l^3
  gn : n ∣ -g-1

theorem make (cp : IsCoprime 3 n) (cl : IsCoprime l n) (lp : 1≤l) (pp : 3≤p)
    (d : l^4*p=243) (e : 9 ∣ l*p) (h : 9 ∣ n-l^3-1) :
    ∃ f g, Frame n l p f g := by
  have z : 9 ∣ l*p*n := dvd_mul_of_dvd_left e _
  obtain ⟨⟨u,i⟩,⟨v,j⟩⟩ := coeffs z
  obtain ⟨k,q⟩ := h
  obtain ⟨m,r⟩ := e
  refine ⟨n*P (l*p*n)-l^3,l*p*n*v-1,cp,cl,lp,pp,d,⟨m,r⟩,?_,?_,
    ⟨n*u+k,?_⟩,⟨-m*n*v,?_⟩,⟨-P (l*p*n),by ring⟩,⟨-l*p*v,by ring⟩⟩
  · unfold F
    linear_combination d
  · unfold G
    linear_combination l*p*n*j
  · linear_combination n*i+q
  linear_combination -n*v*r

theorem frames (h : n%9=1 ∨ n%9=2) : ∃ l p f g, Frame n l p f g := by
  rcases h with i|j
  · have cp : IsCoprime 3 n := ⟨-(n/3),1,by omega⟩
    exact ⟨3,3,make cp cp (by decide) (by decide) (by decide) (by decide) (by norm_num;omega)⟩
  have cp : IsCoprime 3 n := ⟨n/3+1,-1,by omega⟩
  exact ⟨1,243,make cp ⟨1,0,by ring⟩ (by decide) (by decide) (by decide) (by decide) (by norm_num;omega)⟩

#print axioms coeffs
#print axioms make
#print axioms frames
end Toric.High

end ThreeCubesResearch.NX
