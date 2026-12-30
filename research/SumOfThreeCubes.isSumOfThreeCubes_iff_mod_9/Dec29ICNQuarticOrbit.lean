import Dec29ICNPellGap
import Dec29ICNSexticLine

/-! Three integral images on a polynomial family of diagonal cubics. -/

namespace ThreeCubesResearch.ICN.QuarticOrbit

variable {R : Type*} [CommRing R]

def u (n q : R) := 9*n^3*q^4
def t (n q : R) := 3*n*q
def h (n q : R) := 9*n^2*q^3
def j (n q : R) := 27*n^4*q^6
def m (n q : R) := (u n q)^3-n

theorem orbit (n q : R) :
    let a := u n q
    let s := t n q
    let r := h n q
    a^3-m n q=n ∧
    (a+s)^3-m n q=n*(1+r)^3 ∧
    (a-s)^3-m n q=n*(1-r)^3 := by
  dsimp only
  unfold m u t h
  refine ⟨?_,?_,?_⟩ <;> ring

theorem pairwise (n q : R) :
    let a := u n q
    let s := t n q
    let r := h n q
    3*(a+s)-s*(1+r)=2*s ∧
    3*(a-s)+s*(1-r)= -2*s ∧
    (1+r)-3*n*q^2*s=1 ∧ (1-r)+3*n*q^2*s=1 ∧
    1+r+(1-r)=2 := by
  dsimp only
  unfold u t h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem factor (n q : R) :
    m n q = n*(j n q-1)*(j n q+1) ∧
    j n q = 3*(3*n^2*q^3)^2 ∧
    1+j n q = 1+3*(3*n^2*q^3)^2 ∧
    3*j n q = (h n q)^2 := by
  unfold m u j h
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem gap {n a b d r s : ℤ} (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hr : 0<r) (hrs : r<s)
    (he : a^3-n=d*r^3) (hf : b^3-n=d*s^3) :
    a^2 < n*s := by
  have hs : 0<s := hr.trans hrs
  let z := (b*r)^2 + b*r*(a*s) + (a*s)^2
  have eq : (a*s-b*r)*z = n*(s^3-r^3) := by
    unfold z
    linear_combination s^3*he-r^3*hf
  have hsr : r^3<s^3 := by
    have h := mul_pos (sub_pos.mpr hrs)
      (show 0 < s^2+s*r+r^2 by positivity)
    linarith
  have hz : 0<z := by unfold z; positivity
  have hba : 0<a*s-b*r := by
    apply pos_of_mul_pos_left _ hz.le
    rw [eq]
    exact mul_pos hn (sub_pos.mpr hsr)
  have h1 : 1≤a*s-b*r := by omega
  have h2 := mul_le_mul_of_nonneg_right h1 hz.le
  have hl : (a*s)^2 < z := by
    unfold z
    linarith [show 0 < (b*r)^2+b*r*(a*s) by positivity]
  apply lt_of_mul_lt_mul_right _ (show 0≤s^2 by positivity)
  linarith [show 0 < n*r^3 by positivity]

#print axioms orbit
#print axioms pairwise
#print axioms factor
#print axioms gap
end ThreeCubesResearch.ICN.QuarticOrbit
