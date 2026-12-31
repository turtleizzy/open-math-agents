import Dec30VTGlobal

/-! Ignoring a fixed finite set of primes does not suffice for positive density. -/
namespace ThreeCubesResearch.VT.Ban

open CubeDetect Filter Topology Bridge.Reflect

set_option maxHeartbeats 2400000

variable {d m k n : ℤ} {p : ℕ}

theorem skip (u : d≠0) (i : Noncube m) : Noncube (d^3*m) := by
  intro x h
  apply i (x/d)
  push_cast at h
  rw [div_pow,div_eq_iff (pow_ne_zero 3 (by exact_mod_cast u : (d:ℚ)≠0)),h,mul_comm]

theorem unskip (i : Detect 3 (d^3*m) p) : ¬(p:ℤ)∣d ∧ Detect 3 m p := by
  constructor
  · intro v
    exact i.2.2 0 (by push_cast;rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr v];norm_num)
  refine ⟨i.1,i.2.1,?_⟩
  intro x h
  exact i.2.2 (d*x) (by rw [mul_pow,h];push_cast;rfl)

def Test (d k n : ℤ) :=
  ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣d → (p:ℤ)∣k → ∃ y : ZMod p, y^3=n

def Linear (d m n : ℤ) := Test d (n-m) n

def Quadratic (d k n : ℤ) := ∃ t : ℤ, 3*t=k^3*n ∧ Test d (t^2-t+1) n

theorem linear_skip (u : d≠0) (v : Noncube m) :
    Tendsto (freq (fun n : ℕ => Linear d m n)) atTop (𝓝 0) := by
  apply Avoid.zero _ (skip u v)
  intro p h
  obtain ⟨j,i⟩ := unskip h
  refine ⟨m,?_⟩
  intro n q e
  have l : (p:ℤ)∣(n:ℤ)-m := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [e,sub_self]
  obtain ⟨y,r⟩ := q p i.1 j l
  exact i.2.2 y (by rw [r,Int.cast_natCast,e])

theorem quadratic_skip (u : d≠0) (a : k∣9) :
    Tendsto (freq (fun n : ℕ => Quadratic d k n)) atTop (𝓝 0) := by
  apply Avoid.zero _ (skip u three)
  intro p h
  obtain ⟨b,i⟩ := unskip h
  let : Fact p.Prime := ⟨i.1⟩
  obtain ⟨r,v,j⟩ := forbidden i
  have c : (3:ZMod p)≠0 := by
    intro l
    exact i.2.2 0 (by push_cast;rw [l];norm_num)
  have l : (k:ZMod p)≠0 := by
    intro z
    have q : (p:ℤ)∣9 := ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z).trans a
    have f := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr q
    apply pow_ne_zero 2 c
    rw [show (3:ZMod p)^2=((9:ℤ):ZMod p) by norm_num,f]
  refine ⟨3*r/k^3,?_⟩
  rintro n ⟨t,e,g⟩ q
  have m : (k:ZMod p)^3*n=3*r := by rw [q,mul_div_cancel₀ _ (pow_ne_zero 3 l)]
  have w : (t:ZMod p)=r := by
    apply mul_left_cancel₀ c
    rw [←m]
    simpa using congrArg (Int.cast (R:=ZMod p)) e
  have f : (p:ℤ)∣t^2-t+1 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [w,v]
  obtain ⟨y,nj⟩ := g p i.1 b f
  apply j (k*y)
  rw [mul_pow,nj,Int.cast_natCast,m]

def Escape (d n : ℤ) :=
  Linear d 3 n ∨ Linear d (-3) n ∨
    Quadratic d 1 n ∨ Quadratic d (-1) n ∨ Quadratic d 3 n ∨ Quadratic d (-3) n ∨
    Quadratic d 9 n ∨ Quadratic d (-9) n

theorem escape_zero (u : d≠0) : Tendsto (freq (fun n : ℕ => Escape d n)) atTop (𝓝 0) :=
  either (linear_skip u three) (either (linear_skip u neg_three)
  (either (quadratic_skip u (k:=1) (by decide)) (either (quadratic_skip u (k:= -1) (by decide))
  (either (quadratic_skip u (k:=3) (by decide)) (either (quadratic_skip u (k:= -3) (by decide))
  (either (quadratic_skip u (k:=9) (by decide)) (quadratic_skip u (k:= -9) (by decide))))))))

#print axioms linear_skip
#print axioms quadratic_skip
#print axioms escape_zero

end ThreeCubesResearch.VT.Ban
