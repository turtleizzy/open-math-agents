import MixedResolventSmallPlaces

/-! Arithmetic in the Brauer evaluation on the split-resolvent surface.
The quaternion and cubic-symbol identifications themselves use local
reciprocity. Here the Hensel chart is proved for every prescribed slope,
and the two finite tables are evaluated using kernel computation. -/
namespace ThreeCubesResearch.MixedResolventBrauerArithmetic
open Polynomial MixedResolventSmallPlaces

private theorem norm_unit (x : ℤ_[3]) (h : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 := by
  apply le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
  intro z
  apply h
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  exact (PadicInt.norm_lt_one_iff_dvd _).1 z

private theorem linear_mod_three (D E F s : ℤ_[3]) (hd : PadicInt.toZMod D ≠ 0) :
    ∃ Y : ℤ_[3], s + D*Y + 3*E*Y^2 + 3*F*Y^3 = 0 := by
  let G : Polynomial ℤ_[3] := C s + C D*X + C (3*E)*X^2 + C (3*F)*X^3
  let r : ZMod 3 := -(PadicInt.toZMod s)/(PadicInt.toZMod D)
  let a : ℤ_[3] := (r.val : ℕ)
  have ha : PadicInt.toZMod a = r := by simp [a]
  have ev : G.aeval a = s + D*a + 3*E*a^2 + 3*F*a^3 := by simp [G]
  have der : G.derivative.aeval a = D + 6*E*a + 9*F*a^2 := by
    simp [G, derivative_mul, derivative_pow]; ring
  have zero : PadicInt.toZMod (G.aeval a) = 0 := by
    rw [ev]
    simp [ha,r,map_ofNat,show (3:ZMod 3)=0 by decide]
    field_simp
    ring
  have small : ‖G.aeval a‖ < 1 := by
    apply (PadicInt.norm_lt_one_iff_dvd _).2
    rwa [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at zero
  have unit : ‖G.derivative.aeval a‖ = 1 := by
    apply norm_unit
    simpa [der,map_ofNat,show (6:ZMod 3)=0 by decide,show (9:ZMod 3)=0 by decide] using hd
  obtain ⟨Y,hY,_⟩ := hensels_lemma (F:=G) (a:=a) (by simpa only [unit,one_pow] using small)
  exact ⟨Y, by simpa [G] using hY⟩

/-- Every triadic unit with n ≡ 3m³ modulo nine admits all slopes h for
(m+x) modulo rational scalars, with both rational denominators units. -/
theorem at_three_all_slopes (n m h : ℤ_[3]) (hm : PadicInt.toZMod m ≠ 0)
    (hn : (9:ℤ_[3]) ∣ n-3*m^3) :
    ∃ u k : ℤ_[3], f m u k = n ∧ u+m*k = h*(m+u+2*(m*k)) ∧
      PadicInt.toZMod (m+u+2*(m*k)) ≠ 0 := by
  have z3 : (3:ZMod 3)=0 := by decide
  obtain ⟨j,hj⟩ := isUnit_iff_dvd_one.mp (PadicInt.isUnit_iff.2 (norm_unit (2-3*h) (by
    simp only [map_sub,map_mul,map_ofNat,z3,zero_mul,sub_zero]; decide)))
  obtain ⟨i,hi⟩ := isUnit_iff_dvd_one.mp (PadicInt.isUnit_iff.2 (norm_unit m hm))
  let w := (2*h-1)*m*j
  have hw : (2-3*h)*w = (2*h-1)*m := by
    dsimp [w]
    linear_combination -(2*h-1)*m*hj
  obtain ⟨d,hd⟩ := hn
  let D := (1-3*h)*m^2+(6-12*h)*m*w+(6-9*h)*w^2
  let E := 3*h^2*m+9*h^2*w-6*h*w-m
  let F := -(3*h-2)*(3*h-1)
  obtain ⟨Y,hY⟩ := linear_mod_three D E F (m^2*w+m*w^2-d) (by
    simpa [D,map_ofNat,z3,show (6:ZMod 3)=0 by decide,show (9:ZMod 3)=0 by decide,
      show (12:ZMod 3)=0 by decide] using pow_ne_zero 2 hm)
  let u := m+w+3*Y*(1-2*h)
  let t := w-3*Y*(1-h)
  have hmt : m*(i*t)=t := by calc
    m*(i*t) = (m*i)*t := by ring
    _ = t := by rw [←hi,one_mul]
  refine ⟨u,i*t,?_,?_,?_⟩
  · unfold f
    rw [mul_assoc 2 m (i*t),hmt]; dsimp only [u,t]
    dsimp only [D,E,F] at hY
    linear_combination 9*hY-hd
  · rw [hmt]; dsimp [u,t]; linear_combination hw
  · rw [hmt]; dsimp [u,t]
    simpa [map_ofNat,z3,show ∀ a b : ZMod 3, a+b+2*b=a by decide,
      show ∀ a : ZMod 3, a+a≠0 ↔ a≠0 by decide,←add_assoc] using hm

/-- The valuation and unit parts used in the usual dyadic Hilbert formula. -/
abbrev dyadicPair (x y : ℤ) (a b : ℕ) (bit : ℤ) : Prop :=
  let u := x / (2:ℤ)^a
  let v := y / (2:ℤ)^b
  x = 2^a*u ∧ y = 2^b*v ∧ u%2=1 ∧ v%2=1 ∧
    (((u-1)/2)*((v-1)/2)+(a:ℤ)*((v*v-1)/8)+(b:ℤ)*((u*u-1)/8))%2 = bit

abbrev DyadicRow := ℤ × ℤ × ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℤ

def dyadicRows : List DyadicRow :=
  [(-3,-1,-1,0,0,0,2,2,0),(-21,-1,-2,1,0,0,1,3,1),
   (-10,-2,-1,0,1,2,2,2,0),(-78,-2,-1,-2,1,2,2,2,1),
   (-316,-2,-1,-3,2,3,3,3,0),(-28,-2,1,-1,2,3,3,3,1)]

def checkDyadic (r : DyadicRow) : Bool :=
  let (n,m,u,k,e,i,j,l,bit) := r
  let t := m*k
  let A := 2*u+t
  decide (f m u k = n ∧ n%(2:ℤ)^(e+1)=2^e ∧
    dyadicPair (n*m) (2*A*(u-t)) i j bit ∧ dyadicPair (n*m) (2*A*(u+2*t)) i l bit)

theorem dyadic_table : dyadicRows.all checkDyadic = true := by decide

def smallRows : List (ℕ × ℕ × ℕ) :=
  [(5,3,3),(7,3,2),(11,3,3),(13,2,1),(17,2,2),(19,4,1),(23,7,17),(29,10,10),
   (31,6,13),(37,6,18),(41,8,8),(43,4,4),(47,11,29),(53,2,18),(59,3,17),(61,23,6),
   (67,1,14),(71,21,47),(73,36,8),(79,24,53)]

def checkSmall (row : ℕ × ℕ × ℕ) : Bool :=
  let (p,a,b) := row
  let c := (2*a + p - b)%p
  let s := if p=7 ∨ p=13 then p-1 else 1
  (2*a*b*c+1)%p==0 && (a*b)^((p-1)/2)%p==s && (a*c)^((p-1)/2)%p==s

theorem small_table : smallRows.all checkSmall = true := by decide

#print axioms at_three_all_slopes
#print axioms dyadic_table
#print axioms small_table
end ThreeCubesResearch.MixedResolventBrauerArithmetic
