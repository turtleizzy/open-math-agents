import Dec30LCEligible

/-! The polynomial window implies every gap and length input to the finite estimate. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

open SCrit SCrit.Dyadic

variable {A₀ : Finset α} {base : α → ℕ} {E : Finset ℕ} {N Q : ℕ}

open SumOfThreeCubes

variable {P : Finset ℕ} {u : ℕ}

open RootBarrier
variable {c d r₀ : ℕ}

set_option exponentiation.threshold 1400100

def Stable (T : ℕ → Vec) (b d : ℕ) :=
  ∀ q : ℕ, 2^(660*b) ≤ q → q ≤ 2^(670*b) → d ∣ q →
    ∀ v : Vec, v ≠ 0 → Seven.parallel q v (T q) → (q:ℤ)^2 < (b:ℤ)^1400000 * sz v^3

structure Zone (n : ℤ) (T : ℕ → Vec) (a b d : ℕ) : Prop where
  nz : n ≠ 0
  scale : Scale a b
  big : 2682 ≤ b
  cost : n.natAbs ≤ b
  elig : Eligible n d
  low : 2^(660*b) ≤ d
  high : d ≤ 2^(661*b)
  stable : Stable T b d

theorem Zone.regular (row : Row n T) (x : Zone n T a b d)
    (s : Eligible n q) (t : q ≤ 2^(2*b)) :
    Reg T (bits a (excluded n)) (excluded n) (8*a) (d*q) ∧
      3*(modAt (d*q) (bits a (excluded n)):ℤ)^4+|n| ≤ 2^(2^(a^4):ℕ) := by
  have bp := x.elig.mul s
  have lo := x.low.trans (Nat.le_mul_of_pos_right d s.pos)
  have hi : d*q ≤ 2^(663*b) := by
    apply (Nat.mul_le_mul x.high t).trans
    rw [←pow_add,show 661*b+2*b = 663*b by omega]
  have e := Subset.refl (bits a (excluded n))
  have c := x.scale.interval lo hi e
  refine ⟨?_,x.scale.len x.big x.cost c.2⟩
  have w := eligible_mod x.nz bp e
  have y := x.big
  apply setup_of_lower row bp.pos (primes_cube _ _) w.good e (by positivity : 0 < (b:ℤ)^1400000)
    (x.scale.small (by omega))
  intro I i v r z
  have l := x.scale.interval lo hi i
  exact (x.stable _ l.1 l.2 ((dvd_mul_right d q).trans (dvd_mul_right _ _)) v r z).le

theorem zone_exists (row : Row n T) (slow : Slow 1 3 T)
    (no : ¬ IsSumOfThreeCubes n) (hm : 65536 ≤ m) (r : ℕ) :
    ∃ j b d, r ≤ b ∧ Zone n T (m*2^j) b d := by
  have nz : n ≠ 0 := fun h => no ⟨0,0,0,by simp [h]⟩
  obtain ⟨p,_,hp,good,f⟩ := SCrit.Window.active_outside row slow no ∅
  obtain ⟨b,hb,v⟩ := SCrit.Window.uniform row slow no f
    (2^(m^4)+2682+r+n.natAbs+p)
  have powpos : 0 < (2:ℕ)^(m^4) := Nat.two_pow_pos _
  obtain ⟨j,l⟩ := scale_exists hm (show 2^(m^4) < b by omega)
  obtain ⟨d,s,u,t,k⟩ := extra_power (b:=b) hp ((show p ≤ b by omega).trans Nat.lt_two_pow_self.le)
  have z : 2^(650*b) ≤ d := (Nat.pow_le_pow_right (by decide)
    (show 650*b ≤ 660*b by omega)).trans u
  exact ⟨j,b,d,by omega,nz,l,by omega,by omega,⟨s.pos,k _ good⟩,u,t,
    fun q lo hi i => v q lo hi d i s z⟩

#print axioms Zone.regular
#print axioms zone_exists

end
end ThreeCubesResearch.LC
