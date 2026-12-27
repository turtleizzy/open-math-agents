import Dec27CRLift
import Dec27CRLine

/-! Local points on the integral lines. The condition on a at five
will keep the real quadratic Pell discriminant nonsquare. -/
namespace ThreeCubesResearch.CubicReturn.Line

def valid (n : ℤ) := n%9≠4 ∧ n%9≠5
def localLine (n M : ℤ) := ∃ a u r : ℤ, M ∣ 4*(r^3-n)-B a*u^3 ∧
    (2∣M → 2∣a-1) ∧ (5∣M → 5∣a)

variable {p : ℕ} [Fact p.Prime]

private theorem field_pair {n : ZMod p} (h : n≠0 ∨ p=5) :
    ∃ x y : ZMod p, 4*x^3+y^3=4*n ∧ (x≠0 ∨ y≠0) := by
  by_cases hn : n=0
  · have ep := h.resolve_left (by simp [hn])
    subst p
    exact ⟨1,1,by rw [hn]; norm_num; exact_mod_cast ZMod.natCast_self 5,Or.inl one_ne_zero⟩
  obtain ⟨x,y,e⟩ := weighted p n
  refine ⟨x,2*y,by linear_combination 4*e,?_⟩
  by_cases hx : x=0
  · right
    intro he
    apply hn
    rw [hx] at e
    linear_combination y^2*he-e
  exact Or.inl hx

private theorem prime_pair (hp : 5≤p) (n : ℤ) (h : (n:ZMod p)≠0 ∨ p=5) (k : ℕ) :
    ∃ u r : ℤ, (p:ℤ)^k ∣ 4*(r^3-n)-B 0*u^3 := by
  obtain ⟨x,y,e,ne⟩ := field_pair h
  have nz (b : ℕ) (l : 0<b) (t : b<p) : (b:ZMod p)≠0 :=
    fun f => (Nat.not_dvd_of_pos_of_lt l t) ((CharP.cast_eq_zero_iff (ZMod p) p b).mp f)
  have h₃ : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  have h₄ : (4:ZMod p)≠0 := nz 4 (by decide) (by omega)
  rcases ne with hx|hy
  · let b : ℤ := 4*n-(y.val:ℤ)^3
    have root : (p:ℤ)∣4*(x.val:ℤ)^3-b := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      simp [b]
      linear_combination e
    have der : ((3*4*(x.val:ℤ)^2:ℤ):ZMod p)≠0 := by
      simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
      exact mul_ne_zero (mul_ne_zero h₃ h₄) (pow_ne_zero 2 hx)
    obtain ⟨r,h⟩ := cube_regular p _ _ _ der root k
    refine ⟨y.val,r,?_⟩
    convert h using 1
    unfold b B
    ring
  let b : ℤ := 4*n-4*(x.val:ℤ)^3
  have root : (p:ℤ)∣1*(y.val:ℤ)^3-b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simp [b]
    linear_combination e
  have der : ((3*1*(y.val:ℤ)^2:ℤ):ZMod p)≠0 := by
    simpa using mul_ne_zero h₃ (pow_ne_zero 2 hy)
  obtain ⟨u,h⟩ := cube_regular p _ _ _ der root k
  refine ⟨u,x.val,?_⟩
  convert h using 1
  unfold b B
  ring

private theorem ordinary (hp : 5≤p) (n : ℤ) (k : ℕ) :
    ∃ a u r : ℤ, (p:ℤ)^k∣4*(r^3-n)-B a*u^3 ∧ (p=5 → 5∣a) := by
  by_cases h : (n:ZMod p)≠0 ∨ p=5
  · obtain ⟨u,r,e⟩ := prime_pair hp n h k
    exact ⟨0,u,r,e,fun _ => dvd_zero _⟩
  push Not at h
  have h₆ : ((6:ℤ):ZMod p)≠0 := by
    have h₂ : (2:ZMod p)≠0 := fun e => (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using e))
    have h₃ : (3:ZMod p)≠0 := fun e => (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
      ((CharP.cast_eq_zero_iff (ZMod p) p 3).mp (by simpa using e))
    rw [show ((6:ℤ):ZMod p)=2*3 by norm_num]
    exact mul_ne_zero h₂ h₃
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h.1
  have root : (p:ℤ)∣1-(1-4*n) := by
    rw [show 1-(1-4*n)=n*4 by ring]
    exact dvd_mul_of_dvd_left dv _
  obtain ⟨a,e⟩ := sixth_regular p _ h₆ root k
  refine ⟨a,1,0,?_,fun eq => (h.2 eq).elim⟩
  convert dvd_neg.mpr e using 1
  · rfl
  unfold B
  ring

private theorem three (n : ℤ) (hn : valid n) (k : ℕ) :
    ∃ a u r : ℤ, (3:ℤ)^k ∣ 4*(r^3-n)-B a*u^3 := by
  by_cases h : 9∣n
  · obtain ⟨a,e⟩ := sixth_three (1-4*n) (by omega) k
    refine ⟨a,1,0,?_⟩
    convert dvd_neg.mpr e using 1
    · rfl
    unfold B
    ring
  unfold valid at hn
  by_cases hh : n%9=1 ∨ n%9=8
  · obtain ⟨c,nz,d⟩ : ∃ c : ℤ, ¬3∣4*c^2 ∧ 9∣4*c^3-4*n := by
      rcases hh with e|e
      · exact ⟨1,by decide,by norm_num;omega⟩
      exact ⟨-1,by decide,by norm_num;omega⟩
    obtain ⟨r,hr⟩ := cube_three _ _ _ nz d k
    refine ⟨0,0,r,?_⟩
    convert hr using 1
    ring
  obtain ⟨r,c,nz,d⟩ : ∃ r c : ℤ, ¬3∣1*c^2 ∧ 9∣1*c^3-(4*n-4*r^3) := by
    by_cases e : n%9=2
    · exact ⟨0,-1,by decide,by norm_num;omega⟩
    by_cases e' : n%9=7
    · exact ⟨0,1,by decide,by norm_num;omega⟩
    by_cases e'' : n%9=3
    · exact ⟨1,-1,by decide,by norm_num;omega⟩
    exact ⟨-1,1,by decide,by norm_num;omega⟩
  obtain ⟨u,hu⟩ := cube_three _ _ _ nz d k
  refine ⟨0,u,r,?_⟩
  convert hu using 1
  unfold B
  ring

private theorem index_eq {q : ℕ} (hq : q.Prime) (k : ℕ) (h : (q:ℤ)∣(p:ℤ)^k) : p=q := by
  have p₀ : p.Prime := Fact.out
  have d := hq.dvd_of_dvd_pow (by exact_mod_cast h : q∣p^k)
  exact ((p₀.eq_one_or_self_of_dvd q d).resolve_left hq.ne_one).symm

theorem local_prime (n : ℤ) (hn : valid n) (k : ℕ) :
    localLine n ((p:ℤ)^k) := by
  have h₂ : (2:ℤ)∣(p:ℤ)^k → p=2 := fun h => index_eq (by decide : Nat.Prime 2) k h
  have h₅ : (5:ℤ)∣(p:ℤ)^k → p=5 := fun h => index_eq (by decide : Nat.Prime 5) k h
  have h : p.Prime := Fact.out
  by_cases e : p=2
  · subst p
    let r := n%2
    obtain ⟨a,ha,d⟩ := sixth_two (1+4*(r^3-n)) (by
      have : r=0 ∨ r=1 := by unfold r;omega
      rcases this with e|e <;> rw [e] <;> norm_num <;> unfold r at e <;> omega) k
    refine ⟨a,1,r,?_,fun _ => ha,fun t => (by have := h₅ t;omega)⟩
    norm_num
    convert dvd_neg.mpr d using 1
    · rfl
    unfold B
    ring
  by_cases e' : p=3
  · subst p
    obtain ⟨a,u,r,d⟩ := three n hn k
    exact ⟨a,u,r,by simpa using d,fun t => (e (h₂ t)).elim,fun t => by have := h₅ t;omega⟩
  have lo := h.two_le
  have ne : p≠4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ h)
  obtain ⟨a,u,r,d,f⟩ := ordinary (p:=p) (by omega) n k
  exact ⟨a,u,r,d,fun t => (e (h₂ t)).elim,fun t => f (h₅ t)⟩

#print axioms local_prime
end ThreeCubesResearch.CubicReturn.Line
