import Dec30VTRing

/-! The square coefficient of a nonzero power never vanishes. -/
namespace ThreeCubesResearch.VT.Unit

set_option maxHeartbeats 2400000

def near (d : ℤ) (x : T) : T := ⟨1+3*d*x.a,3*d*x.b,3*d*x.c⟩

def next (d : ℤ) (x : T) : T :=
  let y := x.mul x
  let z := x.mul y
  ⟨x.a+3*d*(y.a+d*z.a),x.b+3*d*(y.b+d*z.b),x.c+3*d*(y.c+d*z.c)⟩

variable {d : ℤ} {x y : T} {n : ℕ}

theorem cube_near (d : ℤ) (x : T) : pow (near d x) 3=near (3*d) (next d x) := by
  rw [three]
  ext <;> simp only [near,next,T.mul] <;> ring

theorem remain (d : ℤ) (a : ¬3∣x.c) : ¬3∣(next d x).c := by
  unfold next
  dsimp
  rw [mul_assoc]
  omega

theorem coeff (d : ℤ) (x : T) (n : ℕ) :
    ∃ y, pow (near d x) n=near d y ∧ y.c≡(n:ℤ)*x.c [ZMOD 3] := by
  induction n with
  | zero => exact ⟨⟨0,0,0⟩,by ext <;> simp [pow,near,E],by simp⟩
  | succ n ih =>
    obtain ⟨y,e,f⟩ := ih
    let z := x.mul y
    refine ⟨⟨x.a+y.a+3*d*z.a,x.b+y.b+3*d*z.b,x.c+y.c+3*d*z.c⟩,?_,?_⟩
    · rw [pow,e]
      ext <;> simp only [z,near,T.mul] <;> ring
    apply Int.modEq_of_dvd
    obtain ⟨k,h⟩ := Int.modEq_iff_dvd.mp f
    exact ⟨k-d*z.c,by dsimp;linear_combination h⟩

theorem near_zero (b : d≠0) (a : ¬3∣x.c) (h : (pow (near d x) n).c=0) : n=0 := by
  induction n using Nat.strong_induction_on generalizing d x with
  | h n ih =>
    by_cases i : n=0
    · exact i
    obtain ⟨y,e,f⟩ := coeff d x n
    rw [e] at h
    have u : y.c=0 := (mul_eq_zero.mp h).resolve_left (by exact mul_ne_zero (by decide) b)
    rw [u] at f
    have j : (3:ℤ)∣(n:ℤ) := (Int.prime_three.dvd_or_dvd
      (Int.modEq_zero_iff_dvd.mp f.symm)).resolve_right a
    have k : 3∣n := by exact_mod_cast j
    obtain ⟨m,rfl⟩ := k
    rw [←e,thrice,cube_near] at h
    have w := ih m (by omega) (mul_ne_zero (by decide) b) (remain d a) h
    omega

theorem round_zero (b : (pow x 3)=near 1 y) (a : ¬3∣y.c)
    (h : (pow x n).c=0) (u : ¬3∣x.c) (v : ¬3∣(pow x 2).c) : n=0 := by
  have r : n=n%3+3*(n/3) := (Nat.mod_add_div n 3).symm
  rw [r,add,thrice,b] at h
  obtain ⟨z,e,_⟩ := coeff 1 y (n/3)
  rw [e] at h
  have j : 3∣(pow x (n%3)).c := by
    let p := pow x (n%3)
    exact ⟨-p.a*z.c-p.b*z.b-p.c*z.a+6*p.c*z.c,
      by change p.c = _;change (p.mul (near 1 z)).c=0 at h;
         simp only [T.mul,near] at h;linear_combination h⟩
  have i : n%3=0 := by
    by_contra ne
    rcases show n%3=1 ∨ n%3=2 by omega with l|l
    · rw [l,pow,pow,right] at j
      exact u j
    exact v (l ▸ j)
  rw [←e,i,pow,left] at h
  have := near_zero (by decide : (1:ℤ)≠0) a h
  omega

theorem orbit_zero (j : Orbit x) (g : x.c=0) : x=E := by
  rcases j with ⟨n,rfl⟩|⟨n,rfl⟩
  · have := round_zero (y:=⟨-26,-31,16⟩) (by rfl) (by decide) g (by decide) (by decide)
    rw [this,pow]
  have := round_zero (y:=⟨55754,-5459,8723⟩) (by rfl) (by decide) g (by decide) (by decide)
  rw [this,pow]

#print axioms near_zero
#print axioms orbit_zero

end ThreeCubesResearch.VT.Unit
