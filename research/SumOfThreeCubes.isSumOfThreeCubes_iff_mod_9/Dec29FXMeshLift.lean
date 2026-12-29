import Dec29FXMeshRank

/-! Preserving a lower bound for the shortest vector on choosing one prime digit. -/
namespace ThreeCubesResearch.FX.Mesh

open ThreeCubesResearch.Stride

variable {p q : ℕ} [Fact p.Prime] {a b D : ℤ}

def next (q : ℕ) (a : ℤ) (i : ZMod p) : ℤ := a+q*(i.val:ℤ)

theorem basis_next (q : ℕ) (a b : ℤ) (d : Dig p) (x : Vec) :
    basis (q*p) (next q a d.1) (next q b d.2) x =
    basis q a b (basis p d.1.val d.2.val x) := by
  ext i
  fin_cases i <;> simp [next,basis] <;> ring

theorem old_multiple (sep : separated q a b D) (hp : p.Prime)
    {x : Vec} (ne : basis q a b ((p:ℤ) • x) ≠ 0) :
    ((q:ℤ)*p)^2 ≤ (D*sz (basis q a b ((p:ℤ) • x)))^3 := by
  rw [scaled_basis] at ne ⊢
  have nz : basis q a b x ≠ 0 := by intro h;rw [h,smul_zero] at ne;exact ne rfl
  have low := sep _ (basis_line q a b x) nz
  have pos : (1:ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [sc_sz,abs_of_nonneg (by omega : (0:ℤ) ≤ p),mul_left_comm D, mul_pow,mul_pow]
  rw [mul_comm ((q:ℤ)^2)]
  exact mul_le_mul (pow_le_pow_right₀ pos (show 2 ≤ 3 by decide)) low (sq_nonneg _)
    (by positivity : (0:ℤ) ≤ (p:ℤ)^3)

theorem bad_ray (sep : separated q a b D) (d : Dig p)
    (bad : ¬separated (q*p) (next q a d.1) (next q b d.2) D) :
    ∃ h : Vec, ray d h ∧ basis q a b h ≠ 0 ∧
      (D*sz (basis q a b h))^3 < ((q:ℤ)*p)^2 := by
  unfold separated at bad
  push Not at bad
  obtain ⟨v,hv,ne,small⟩ := bad
  obtain ⟨x,rfl⟩ := line_basis hv
  rw [basis_next] at ne small
  rw [Nat.cast_mul] at small
  refine ⟨_,?_,ne,small⟩
  have nz : (x 2 : ZMod p) ≠ 0 := by
    intro e
    obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e
    let u : Vec := ![x 0+d.1.val*t,x 1+d.2.val*t,t]
    have eq : basis p d.1.val d.2.val x=(p:ℤ) • u := by
      ext i
      fin_cases i <;> simp [basis,u,ht] <;> ring
    rw [eq] at ne small
    exact small.not_ge (old_multiple sep Fact.out ne)
  simpa [ray,basis] using nz

theorem lift (hq : 0 < q) (hd : 100 ≤ D) (sep : separated q a b D)
    (S : Finset (Dig p)) (many : p < S.card) (large : p^2 ≤ 24*S.card) :
    ∃ d ∈ S, separated (q*p) (next q a d.1) (next q b d.2) D := by
  let : NeZero q := ⟨hq.ne'⟩
  by_contra! bad
  choose u hu nu su using fun i : S => bad_ray sep i.val (bad i.val i.property)
  let v : S → Vec := fun i => basis q a b (u i)
  obtain ⟨i,j,k,rank⟩ := ray.rank many hu
  have rd : det (v i) (v j) (v k) ≠ 0 := by
    unfold v
    rw [basis_det]
    exact mul_ne_zero (by positivity) rank
  let : Nonempty S := ⟨i⟩
  obtain ⟨l,_,m⟩ := Finset.exists_max_image Finset.univ (fun z => sz (v z))
    Finset.univ_nonempty
  let R := sz (v l)
  have hR : 0 < R := sz_pos (nu l)
  have inj : Function.Injective v := (basis_inj hq a b).comp (ray.inj hu)
  have bound : (Fintype.card S:ℤ)*(q:ℤ)^2 ≤ (8*R+1)^3 :=
    full_bound v inj (fun _ => basis_line _ _ _ _) (fun t => m t (Finset.mem_univ _)) rd
  rw [Fintype.card_coe] at bound
  have card : (p:ℤ)^2 ≤ 24*(S.card:ℤ) := by exact_mod_cast large
  have num : (D*R)^3 < ((q:ℤ)*p)^2 := su l
  have size := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ 8*R+1)
    (by omega : 8*R+1 ≤ 9*R) 3
  have last := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ 100*R)
    (mul_le_mul_of_nonneg_right hd hR.le) 3
  have step := mul_le_mul_of_nonneg_right card (sq_nonneg (q:ℤ))
  linarith [show (0:ℤ) ≤ R^3 by positivity]

#print axioms bad_ray
#print axioms lift

end ThreeCubesResearch.FX.Mesh
