import ThreeAdicCubeDensity
import Mathlib

/-! A finite coloring by affine residues at an arbitrary modulus. The
number of colors is the actual number of local solutions for the original
integer before multiplying by a cube unit. -/
noncomputable section
namespace ThreeCubesResearch.ModularCubePointColors
open CancellationCounts Finset

theorem trivial_count (N : ℕ) (n : ℤ) : count N n≤N^3 := by
  unfold count
  calc _ ≤ ∑_ : V N,(1:ℕ) := sum_le_sum (fun _ _ => by split <;> decide)
       _ = _ := by simp [V,Fintype.card_pi]

private theorem split27 {n : ℤ} (nn : n≠0) : ∃(e : ℕ) (u : ℤ),¬27∣u ∧ n=27^e*u := by
  obtain ⟨a,ha|ha⟩ := Int.eq_nat_or_neg n <;> subst n
  · obtain ⟨e,u,hu,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show a≠0 by omega) 27 (by decide)
    exact ⟨e,u,by exact_mod_cast hu,by exact_mod_cast eq⟩
  · obtain ⟨e,u,hu,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show a≠0 by omega) 27 (by decide)
    exact ⟨e,-(u:ℤ),by rw [Int.dvd_neg];exact_mod_cast hu,by rw [eq];push_cast;ring⟩

theorem three_count {n : ℤ} (nn : n≠0) : ∃C : ℕ,0<C ∧ ∀b : ℕ,count (3^b) n≤C*(3^b)^2 := by
  obtain ⟨e,u,hu,rfl⟩ := split27 nn
  let K := 3+3*e
  let C := 3^K+(6*e+rows u)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro b
  by_cases late : K≤b
  · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le late
    have ex : b=k+3+3*e := by dsimp [K] at eq;omega
    rw [ex]
    have good := ThreeAdicCubeDensity.stable k e u hu
    have low : count (3^(k+3+3*e)) (27^e*u) ≤ 3*count (3^(k+3+3*e)) (27^e*u) := by omega
    rw [good] at low
    calc _ ≤ (3^(k+3+3*e))^2*(6*e+rows u) := low
         _ = (6*e+rows u)*(3^(k+3+3*e))^2 := Nat.mul_comm ..
         _ ≤ C*(3^(k+3+3*e))^2 := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  · apply (trivial_count ..).trans
    calc (3^b)^3 = 3^b*(3^b)^2 := by ring
         _ ≤ C*(3^b)^2 := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0<3)
           (by omega : b≤K)).trans (Nat.le_add_right ..))

theorem color {N C q : ℕ} (np : 0<N) (cp : 0<C) (n : ℤ) (A : Finset ℕ) (X : ℕ → Fin 3 → ℤ)
    (count_le : count N n≤C) (cop : ∀p∈A,(q*p).Coprime N)
    (level : ∀p∈A,X p 0^3+X p 1^3+X p 2^3=n*((q*p:ℕ):ℤ)^3) :
    ∃f : ℕ → Fin C,∀p∈A,∀r∈A,f p=f r → ∀i : Fin 3,(N:ℤ)∣(r:ℤ)*X p i-(p:ℤ)*X r i := by
  classical
  let : NeZero N := ⟨np.ne'⟩
  let v (p : ℕ) (i : Fin 3) : ZMod N := (X p i:ZMod N)*(((q*p:ℕ):ZMod N)⁻¹)
  let t (p : ℕ) (i : Fin 3) : Fin N := ⟨(v p i).val,(v p i).val_lt⟩
  let S := (univ : Finset (V N)).filter fun w => sumCubes (fun i => ((w i).val:ℤ))≡n [ZMOD (N:ℤ)]
  have st : S.card=count N n := by simp [S,count]
  have cancel (p) (hp : p∈A) := ZMod.coe_mul_inv_eq_one (q*p) (cop p hp)
  have belongs (p) (hp : p∈A) : t p∈S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,(ZMod.intCast_eq_intCast_iff _ _ _).mp ?_⟩
    simp only [sumCubes,Fin.sum_univ_three,Int.cast_add,Int.cast_pow,Int.cast_natCast,t,ZMod.natCast_zmod_val]
    have eq := congrArg (Int.castRingHom (ZMod N)) (level p hp)
    simp only [map_add,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast] at eq
    calc _ = ((X p 0:ZMod N)^3+(X p 1:ZMod N)^3+(X p 2:ZMod N)^3)*(((q*p:ℕ):ZMod N)⁻¹)^3 := by dsimp [v];ring
         _ = (n:ZMod N)*(((q*p:ℕ):ZMod N)*(((q*p:ℕ):ZMod N)⁻¹))^3 := by rw [eq];ring
         _ = _ := by rw [cancel p hp];ring
  have cap : Fintype.card S≤C := (Fintype.card_coe S).trans_le (st.trans_le count_le)
  let enc (s : S) : Fin C := ((Fintype.equivFin S) s).castLE cap
  have inject : Function.Injective enc := by
    intro a b e
    apply (Fintype.equivFin S).injective
    exact Fin.ext (congrArg (fun z : Fin C => z.val) e)
  let f (p : ℕ) : Fin C := if h : p∈A then enc ⟨t p,belongs p h⟩ else ⟨0,cp⟩
  refine ⟨f,?_⟩
  intro p hp r hr eq i
  simp only [f,dif_pos hp,dif_pos hr] at eq
  have same := congrArg (fun z : S => ((z.val i).val:ZMod N)) (inject eq)
  change ((v p i).val:ZMod N)=((v r i).val:ZMod N) at same
  simp only [ZMod.natCast_zmod_val] at same
  have mul (s : ℕ) (hs : s∈A) : ((s:ZMod N)*v s i)*(q:ZMod N)=(X s i:ZMod N) := by
    calc _ = (X s i:ZMod N)*(((q*s:ℕ):ZMod N)*(((q*s:ℕ):ZMod N)⁻¹)) := by dsimp [v];push_cast;ring
         _ = _ := by rw [cancel s hs,mul_one]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  rw [←mul p hp,←mul r hr,same]
  ring

#print axioms three_count
#print axioms color
end ThreeCubesResearch.ModularCubePointColors
