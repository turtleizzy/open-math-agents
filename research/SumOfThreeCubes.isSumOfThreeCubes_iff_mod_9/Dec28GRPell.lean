import Dec27CRPellReturn
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-!
Two global towers for the quartic Pell ansatz. They include odd and even
hard levels, with an arbitrarily deep mark at three and nested multipliers.
-/

namespace ThreeCubesResearch.GRPell
open SumOfThreeCubes

variable {A Y Q m d r u v : ℤ} {k : ℕ}

def factor (Q m : ℤ) := (m*Q)^2-3

def orbit (Q m d : ℤ) : ℕ → ℤ × ℤ
  | 0 => (m,d)
  | k+1 => let p := orbit Q m d k
           (p.1*factor Q p.1,p.2*((p.1*Q)^2-1))

structure Seed (A Q r m d : ℤ) (k : ℕ) : Prop where
  pell : A*d^2+(m*Q)^2=4
  size : (k:ℤ)+2 < m
  near : (108:ℤ)*9^k∣m*Q-2
  deep : (3:ℤ)^k∣d
  pair : 2∣d
  trace : m ≡ r [ZMOD 108]

theorem Seed.first (h : Seed A Q r m d k) : 108∣m*Q-2 :=
  (dvd_mul_right (108:ℤ) (9^k)).trans h.near

theorem Seed.residue (h : Seed A Q r m d k) :
    (108:ℤ)*9^k∣factor Q m-1 := by
  rw [show factor Q m-1=(m*Q-2)*(m*Q+2) by unfold factor;ring]
  exact dvd_mul_of_dvd_left h.near _

theorem Seed.coprime (h : Seed A Q r m d k) : IsCoprime m (factor Q m) := by
  have hn : ¬3∣m := by
    intro he
    have := dvd_mul_of_dvd_left he Q
    have := h.first
    omega
  have hc := (Int.prime_three.coprime_iff_not_dvd.mpr hn).symm.neg_right
  rw [show factor Q m= -3+m*(m*Q^2) by unfold factor;ring]
  exact hc.add_mul_left_right _

theorem Seed.growth (h : Seed A Q r m d k) (hq : 2≤Q) :
    1<factor Q m ∧ m < m*factor Q m := by
  have hs := h.size
  have h₁ : 3 ≤ m := by omega
  have h₂ : 6 ≤ m*Q := by nlinarith
  have h₃ : 1<factor Q m := by unfold factor;nlinarith
  exact ⟨h₃,lt_mul_of_one_lt_right (by omega) h₃⟩

theorem Seed.next (h : Seed A Q r m d k) (hq : 2≤Q) :
    Seed A Q r (m*factor Q m) (d*((m*Q)^2-1)) (k+1) := by
  have ht : 3∣m*Q+1 := by have := h.first;omega
  constructor
  · unfold factor
    linear_combination ((m*Q)^2-1)^2*h.pell
  · have := h.size
    have := (h.growth hq).2
    omega
  · rw [pow_succ,←mul_assoc,show m*factor Q m*Q-2=(m*Q-2)*(m*Q+1)^2 by
      unfold factor;ring]
    exact mul_dvd_mul h.near (show (9:ℤ)∣(m*Q+1)^2 from pow_dvd_pow_of_dvd ht 2)
  · rw [pow_succ,show (m*Q)^2-1=(m*Q-1)*(m*Q+1) by ring]
    exact mul_dvd_mul h.deep (dvd_mul_of_dvd_right ht _)
  · exact dvd_mul_of_dvd_left h.pair _
  · have hf := (dvd_mul_right (108:ℤ) (9^k)).trans h.residue
    apply Int.ModEq.trans _ h.trace
    rw [Int.modEq_iff_dvd,show m-m*factor Q m= -m*(factor Q m-1) by ring]
    exact dvd_mul_of_dvd_right hf _

theorem path (h : Seed A Q r m d 0) (hq : 2≤Q) (k : ℕ) :
    Seed A Q r (orbit Q m d k).1 (orbit Q m d k).2 k := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.next hq

theorem previous (Q m d : ℤ) {i j : ℕ} (hij : i<j) :
    factor Q (orbit Q m d i).1 ∣ (orbit Q m d j).1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst j;exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_left (ih (by omega)) _

theorem disjoint (h : Seed A Q r m d 0) (hq : 2≤Q) {i j : ℕ} (hij : i<j) :
    IsCoprime (factor Q (orbit Q m d i).1) (factor Q (orbit Q m d j).1) :=
  (path h hq j).coprime.of_isCoprime_of_dvd_left (previous Q m d hij)

theorem exact_level (h : Seed A Q r m d k)
    (ha : 3*A=v*(4*u^3+v^3)) (hy : 3*Y=u*(u^3-2*v^3))
    (he : 9*Q=2*u^6+10*u^3*v^3-v^6) : IsSumOfThreeCubes (3*m) := by
  have hv : 2∣m*A+d := by
    have hq : 2∣m*Q := by have := h.first;omega
    have hm : 2∣m^3*A^3 := by
      have hc := CRPellReturn.duplicate ha hy he
      have ht : 2∣(m*Q)^2 := dvd_pow hq (by decide)
      rw [show m^3*A^3=3*m*(m*Q)^2-4*(m^3*Y^3) by linear_combination m^3*hc]
      exact dvd_sub (dvd_mul_of_dvd_right ht _) (by omega)
    rw [←mul_pow] at hm
    exact dvd_add (Int.prime_two.dvd_of_dvd_pow hm) h.pair
  obtain ⟨x,z,_,_,f⟩ := CRPellReturn.close (CRPellReturn.duplicate ha hy he) h.pell hv
  exact ⟨x,m*Y,z,f.symm⟩

def oddM : ℤ := 2432942156501060698954291620846014142184212429619619309029439314454401
def oddD : ℤ := 75619401509982846297923935846210124472061338017073283899713935651137750

theorem odd_seed : Seed (-1744) 1298 1 oddM oddD 0 := by
  constructor <;> decide +kernel

theorem odd_levels (k : ℕ) :
    let p := orbit 1298 oddM oddD k
    Seed (-1744) 1298 1 p.1 p.2 k ∧ IsSumOfThreeCubes (3*p.1) := by
  have h := path odd_seed (by decide) k
  exact ⟨h,exact_level (u:=-7) (v:=4) (Y:=1099) h (by decide) (by decide) (by decide)⟩

def evenM : ℤ := 11732641244458291942425238465793194857910955408327733171757213847832466076197698899352439184553211411801379063043002682361703180079781239161386905286226104194265585402896041180963298508576203912325148939327929782274058603462552433989089938537953712782967487793985014959358443767994998169638395678973847104666738182917426212236422464338283913622820824198471887763238204833408793430615230662540800755118
def evenD : ℤ := 1067697655746310573423541535965421840568075050269072795605754869820562396466206819380000840692044266594582437124319677276345233737931002735574968797549470531239261465809172695732661737064592152791145830967055078951323143126900878930884003621663669698340036408998867078764623062267235673528928705609915507080517761798747825113274098416682334382444684568993209842865648687825408336629940520580499450690160

theorem even_seed : Seed (-85) 839 82 evenM evenD 0 := by
  constructor <;> decide +kernel

theorem even_levels (k : ℕ) :
    let p := orbit 839 evenM evenD k
    Seed (-85) 839 82 p.1 p.2 k ∧ IsSumOfThreeCubes (3*p.1) := by
  have h := path even_seed (by decide) k
  exact ⟨h,exact_level (u:=-4) (v:=1) (Y:=88) h (by decide) (by decide) (by decide)⟩

#print axioms Seed.next
#print axioms disjoint
#print axioms odd_levels
#print axioms even_levels

end ThreeCubesResearch.GRPell
