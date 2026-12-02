import Mathlib.Tactic
import Mathlib.Data.Int.ModEq

/-! Integral triples and reduced-denominator triples with equal total sum
and equal cube sum. The polynomial parameters interpolate all three
coordinates at the primes dividing the denominator. -/
namespace ThreeCubesResearch.EqualSumTransfer

def first {R : Type*} [CommRing R] (d u v : R) := u-d*u*v

def correction {R : Type*} [CommRing R] (d u v k : R) := -v*(k+u)+d*u*v^2-d^2*k*u*v^2

def second {R : Type*} [CommRing R] (d u v k : R) := v+d*correction d u v k

def short {R : Type*} [CommRing R] (d u v k : R) := -d^2*k*u*v

/-- One list of pair sums is integral. The other has first pair sum
1/d and third pair sum short. The displayed identity equates their products
after clearing d². -/
theorem product_identity {R : Type*} [CommRing R] (d u v k : R) :
    let a := first d u v
    let b := second d u v k
    let c := short d u v k
    (d*(a+b+k)-1-d*c)*c = d^2*a*b*k := by
  dsimp [first,second,correction,short]
  ring

/-- For a represented target, fixing the total sum and requiring a pair
sum exactly 1/d gives this square condition on the other two pair sums. -/
theorem discriminant (d u v k : ℤ) :
    let a := first d u v
    let b := second d u v k
    let c := short d u v k
    (1-d*(a+b+k))^2-4*d^3*a*b*k=(d*(a+b+k)-1-2*d*c)^2 := by
  dsimp only
  linear_combination 4*d*(product_identity d u v k)

/-- Every output with even sum gives an integral representation and another
representation with primitive denominator d and the same coordinate sum. -/
theorem transfer {d u v k s : ℤ}
    (ev : first d u v + second d u v k+k=2*s) :
    let x := s-first d u v
    let y := s-second d u v k
    let z := s-k
    let c := short d u v k
    let X := d*s-1
    let Y := 1+d*c-d*s
    let Z := d*(s-c)
    X^3+Y^3+Z^3=d^3*(x^3+y^3+z^3) ∧
      X+Y+Z=d*(x+y+z) ∧ IsCoprime d X := by
  dsimp only
  constructor
  · have prod := product_identity d u v k
    dsimp only at prod
    rw [ev] at prod
    linear_combination -3*d*prod -
      d^3*(first d u v*s + second d u v k*s + k*s - s^2 -
        (first d u v)^2 - (second d u v k)^2 - k^2 +
        first d u v * second d u v k + first d u v*k + second d u v k*k)*ev
  constructor
  · linear_combination d*ev
  · exact ⟨s,-1,by ring⟩

private theorem corr_congr {m u u' v v' : ℤ} (d k : ℤ)
    (hu : u≡u' [ZMOD m]) (hv : v≡v' [ZMOD m]) :
    correction d u v k≡correction d u' v' k [ZMOD m] := by
  unfold correction
  exact (((hv.neg.mul (Int.ModEq.rfl.add hu)).add
    ((Int.ModEq.rfl.mul hu).mul (hv.pow 2))).sub
    ((Int.ModEq.rfl.mul hu).mul (hv.pow 2)))

/-- At every power of the denominator the polynomial map to the first two
pair sums is surjective, for each fixed value of the third. -/
theorem interpolate (d i j k : ℤ) (a : ℕ) :
    ∃ u v : ℤ, first d u v ≡ i [ZMOD d^a] ∧ second d u v k ≡ j [ZMOD d^a] := by
  induction a with
  | zero => exact ⟨i,j,by simp [Int.ModEq],by simp [Int.ModEq]⟩
  | succ a ih =>
    obtain ⟨u,v,hu,hv⟩ := ih
    let U := i+d*u*v
    let V := j-d*correction d u v k
    have cu : U≡u [ZMOD d^a] := by
      have h := hu.symm.add_right (d*u*v)
      simpa [U,first] using h
    have cv : V≡v [ZMOD d^a] := by
      have h := hv.symm.sub_right (d*correction d u v k)
      simpa [V,second] using h
    refine ⟨U,V,?_,?_⟩
    · have h := (cu.mul cv).mul_left' (c := d)
      rw [←pow_succ'] at h
      convert h.symm.add_left i |>.sub_right (d*(U*V)) using 1 <;> dsimp [first,U,V] <;> ring
    · have h := (corr_congr d k cu cv).mul_left' (c := d)
      rw [←pow_succ'] at h
      calc
        second d U V k = (j-d*correction d u v k)+d*correction d U V k := rfl
        _ ≡ (j-d*correction d u v k)+d*correction d u v k [ZMOD d^(a+1)] := h.add_left _
        _ = j := by ring

/-- A target triple can be matched to any specified precision while a
second, equal-sum triple has reduced denominator d. -/
def HasLift (d m x₀ y₀ z₀ : ℤ) : Prop :=
  ∃ x y z X Y Z : ℤ, x≡x₀ [ZMOD m] ∧ y≡y₀ [ZMOD m] ∧ z≡z₀ [ZMOD m] ∧
    X^3+Y^3+Z^3=d^3*(x^3+y^3+z^3) ∧ X+Y+Z=d*(x+y+z) ∧ IsCoprime d X

def chart {R : Type*} [CommRing R] (d b u v k : R) : Fin 6 → R :=
  let A := first d u v
  let B := second d u v k
  let C := short d u v k
  let T := A+B+k
  ![b*(T-2*A),b*(T-2*B),b*(T-2*k),b*(d*T-2),b*(2+2*d*C-d*T),b*(d*(T-2*C))]

theorem chart_equations {R : Type*} [CommRing R] (d b u v k : R) :
    let w := chart d b u v k
    w 3^3+w 4^3+w 5^3=d^3*(w 0^3+w 1^3+w 2^3) ∧
    w 3+w 4+w 5=d*(w 0+w 1+w 2) := by
  constructor
  · change (b*_)^3+(b*_)^3+(b*_)^3=d^3*((b*_)^3+(b*_)^3+(b*_)^3)
    linear_combination -24*d*b^3*(product_identity d u v k)
  · change b*_+b*_+b*_=d*(b*_+b*_+b*_)
    ring

theorem chart_map {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (d b u v k : R)
    (i : Fin 6) : h (chart d b u v k i)=chart (h d) (h b) (h u) (h v) (h k) i := by
  fin_cases i <;> simp [chart,first,second,short,correction,map_ofNat]

theorem odd_parameters (d : ℤ) (odd : IsCoprime d 2) (a : ℕ) (x₀ y₀ z₀ : ℤ) :
    ∃ u v k : ℤ, let w := chart d 1 u v k
    w 0≡x₀ [ZMOD d^a] ∧ w 1≡y₀ [ZMOD d^a] ∧ w 2≡z₀ [ZMOD d^a] ∧ IsCoprime d (w 3) := by
  obtain ⟨r,t,bez⟩ := (show IsCoprime (d^a) 2 from odd.pow_left)
  let i := t*(y₀+z₀)
  let j := t*(x₀+z₀)
  let k := t*(x₀+y₀)
  obtain ⟨u,v,hu,hv⟩ := interpolate d i j k a
  let A := first d u v
  let B := second d u v k
  let C := short d u v k
  let T := A+B+k
  have ht : 2*t ≡ 1 [ZMOD d^a] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨r,by linear_combination -bez⟩
  have hT : T ≡ i+j+k [ZMOD d^a] := (hu.add hv).add_right k
  refine ⟨u,v,k,?_⟩
  change 1*(T-2*A)≡_ [ZMOD _] ∧ 1*(T-2*B)≡_ [ZMOD _] ∧ 1*(T-2*k)≡_ [ZMOD _] ∧ IsCoprime d (1*(d*T-2))
  simp only [one_mul]
  refine ⟨?_,?_,?_,?_⟩
  · have h := hT.sub (hu.mul_left 2)
    have e : i+j+k-2*i=(2*t)*x₀ := by dsimp [i,j,k]; ring
    exact (h.trans (e ▸ (ht.mul_right x₀))).trans (by simp)
  · have h := hT.sub (hv.mul_left 2)
    have e : i+j+k-2*j=(2*t)*y₀ := by dsimp [i,j,k]; ring
    exact (h.trans (e ▸ (ht.mul_right y₀))).trans (by simp)
  · have h := hT.sub_right (2*k)
    have e : i+j+k-2*k=(2*t)*z₀ := by dsimp [i,j,k]; ring
    exact (h.trans (e ▸ (ht.mul_right z₀))).trans (by simp)
  · obtain ⟨b,c,e⟩ := odd
    exact ⟨b+c*T,-c,by linear_combination e⟩

theorem odd_lift (d : ℤ) (odd : IsCoprime d 2) (a : ℕ) (x₀ y₀ z₀ : ℤ) :
    HasLift d (d^a) x₀ y₀ z₀ := by
  obtain ⟨u,v,k,hx,hy,hz,cop⟩ := odd_parameters d odd a x₀ y₀ z₀
  let w := chart d 1 u v k
  have h := chart_equations d 1 u v k
  exact ⟨w 0,w 1,w 2,w 3,w 4,w 5,hx,hy,hz,h.1,h.2,cop⟩

#print axioms chart_equations
#print axioms chart_map
#print axioms odd_parameters
#print axioms odd_lift

#print axioms product_identity
#print axioms discriminant
#print axioms transfer
#print axioms interpolate
end ThreeCubesResearch.EqualSumTransfer
