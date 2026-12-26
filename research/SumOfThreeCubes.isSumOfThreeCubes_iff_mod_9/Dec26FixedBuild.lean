import Dec26FixedChar

/-! The exact construction in a ring admitting one cubic character
which detects cubes. All steps have unit size in the ring. -/
namespace ThreeCubesResearch.Fixed
open Dec26GCIntersect

variable {R : Type*} [CommRing R]

def Rep (R : Type*) [CommRing R] (n : ℤ) := ∃ x y z : R, x^3+y^3+z^3=(n:R)

structure Seed (n : ℤ) (s c : R) : Prop where
  level : 3*s*c=s^3-n
  two : (red 2 s)^3=1
  three : red 3 s = 0 ∨ (red 3 s)^2=1
  constant : ∃ d : ℤ, red 3 c=d
  factor : ∃ (j : ℕ) (e : R), IsUnit e ∧ s^3=3^j*e ∧ (red 3 e)^2=1

private theorem list_steps {k x s c : R} (hk : IsUnit k)
    (h : ∀ a : R, 2304*a ∈ sums R)
    {t : ℤ} (ht : 2304 ∣ f s c x - (t:R)*k^2) :
    ∃ L : List R, (∀ v ∈ L, ∃ u : R, IsUnit u ∧ v = k*u^3) ∧ f s c x=k*L.sum := by
  obtain ⟨y,hy⟩ := ht
  obtain ⟨j,hj⟩ := hk.exists_right_inv
  obtain ⟨l,hl,he⟩ := (sums R).add_mem (integers t) (h (j^2*y))
  refine ⟨l.map (fun u => k*u),?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,hu,rfl⟩ := hl _ ha
    exact ⟨u,hu,rfl⟩
  · have hm : (l.map (fun u => k*u)).sum=k*l.sum := by
      simpa using List.sum_map_mul_left l (fun u => u) k
    rw [hm,he]
    linear_combination hy-2304*y*(k*j+1)*hj

variable [IsDomain R]

theorem build {n : ℤ} {s c w k : R} (S : Seed n s c)
    (hw : w^2+w+1=0) (h : ∀ a : R, 2304*a ∈ sums R)
    (D : Test R) (hk : IsUnit k) (h3 : (red 3 k)^2=1)
    (hk' : D.χ ((-3*s)*k^2)=0) :
    Rep R n := by
  obtain ⟨t,x,hx⟩ := prepare S.level hw S.two S.three S.constant h3
  obtain ⟨L,hL,he⟩ := list_steps hk h hx
  suffices ∃ y : R, D.χ (Q s c y)=0 by
    obtain ⟨y,hy⟩ := this
    obtain ⟨z,hz⟩ := (D.detects _).mp hy
    refine ⟨y,s-y,z,?_⟩
    rw [hz,residual S.level]
    ring
  by_cases hz : ∀ y, Q s c y ≠ 0
  · refine collision D.mul hz ?_ he
    intro v hv
    rcases hv with rfl|hv
    · exact ⟨hk,hk'⟩
    obtain ⟨u,hu,rfl⟩ := hL _ hv
    obtain ⟨z,eq⟩ := (D.detects _).mp hk'
    refine ⟨hk.mul (hu.pow _),(D.detects _).mpr ⟨z*u^2,?_⟩⟩
    rw [mul_pow,eq]
    ring
  rw [not_forall] at hz
  obtain ⟨y,hy⟩ := hz
  have h0 := Classical.byContradiction hy
  exact ⟨y,(D.detects _).mpr ⟨0,by rw [h0]; ring⟩⟩

end ThreeCubesResearch.Fixed
