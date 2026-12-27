import Dec27UnscaledChart
import Dec27TriLift

/-! The order identities after allowing l/3 in the sextic parameter. -/
namespace ThreeCubesResearch.Unscaled
open NormGrid ThreeFactors

def h {R : Type*} [CommRing R] (n q c l : R) := n*(q*L c l)
def u {R : Type*} [CommRing R] (n q l : R) : Vec R := ⟨-n,2*(q*l)^2,2*(q*l)⟩
def left {R : Type*} [CommRing R] (n q c l t : R) : Vec R :=
  ⟨n*mid q c l t,0,-(q*L c l)⟩
def side {R : Type*} [CommRing R] (n q c l t : R) : Vec R :=
  ⟨h n q c l*t^2+(u n q l).r*t,(u n q l).s*t,1+(u n q l).t*t⟩
def B {R : Type*} [CommRing R] (n q c l t : R) := N n (side n q c l t)

variable {n d q c l t S : ℤ}

theorem Scale.q3 (sc : Scale n d q c) : q^3=n*c := by
  rw [sc.eq]
  linear_combination q*sc.sq

theorem Scale.u_sq (sc : Scale n d q c) (l : ℤ) :
    mul n (u n q l) (u n q l) = ⟨n^2*P c l,0,h n q c l⟩ := by
  apply Vec.ext <;> simp only [mul,u,h,P,L,rho]
  · linear_combination 8*n*l^3*sc.q3
  · ring
  linear_combination 4*q*l^4*sc.q3

theorem Scale.side_product (sc : Scale n d q c) (l t : ℤ) :
    mul n (side n q c l t) (side n q c l (-t)) =
      ⟨n^2*t^2*mid q c l t,n,h n q c l*t^2⟩ := by
  have H := sc.u_sq l
  have hr := congrArg Vec.r H
  have hs := congrArg Vec.s H
  have ht := congrArg Vec.t H
  simp only [mul] at hr hs ht
  apply Vec.ext <;> simp only [mul,side]
  · unfold mid h
    linear_combination -t^2*hr
  · linear_combination -t^2*hs
  · linear_combination -t^2*ht

theorem Scale.product (sc : Scale n d q c) (e : P c l*S=q*top d q c l t) :
    mul n (left n q c l t) (mul n (side n q c l t) (side n q c l (-t))) =
    NormGrid.sc (n^2*P c l) (ThreeFactors.base S 1) := by
  rw [sc.side_product]
  apply Vec.ext <;> simp only [mul,left,h,NormGrid.sc,ThreeFactors.base]
  · unfold top at e
    linear_combination -n^2*e+n^2*t^2*(mid q c l t)^2*sc.eq
  · unfold mid; ring
  ring

theorem Scale.root (sc : Scale n d q c) (l : ℤ) {m z : ℤ} (hz : z^3 ≡ n [ZMOD m])
    (ht : h n q c l*t ≡ ev z (u n q l) [ZMOD m]) (hn : IsCoprime m n) :
    m∣ev z (left n q c l t) := by
  let U := u n q l
  let J := U.s*U.t+U.t*U.s+z*U.t*U.t
  have h1 : ev z (mul n U U) ≡ ev z U * ev z U [ZMOD m] := by
    rw [eval_mul]
    exact Int.modEq_iff_dvd.mpr (by
      obtain ⟨a,ha⟩ := hz.dvd
      exact ⟨-a*J, by rw [ha];unfold J;ring⟩)
  unfold U at h1
  rw [sc.u_sq] at h1
  have hx := h1.trans (ht.mul ht).symm
  apply hn.dvd_of_dvd_mul_left
  suffices e : n*ev z (left n q c l t) =
      h n q c l*t*(h n q c l*t)-ev z ⟨n^2*P c l,0,h n q c l⟩ by
    rw [e]
    exact hx.dvd
  simp only [ev,left,h,mid]
  ring

#print axioms Scale.root
#print axioms Scale.product
end ThreeCubesResearch.Unscaled
