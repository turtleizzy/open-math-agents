import PairLoss
import PairTriangleGrid

namespace A399669
open Filter Topology

/-- Ordered pairs of reduced residues with the required even sum. -/
def pairResidues (m a : ℕ) : Finset (ℕ×ℕ) :=
  (((Finset.range (2*m)).product (Finset.range (2*m))).filter fun v =>
    v.1.Coprime (2*m) ∧ v.2.Coprime (2*m) ∧ v.1+v.2 ≡ 2*a+2 [MOD 2*m])

private lemma mem_cell {m u v N p q : ℕ} :
    (p,q)∈pairTriangle m u v N ↔ p∈Nat.primesLE N ∧ q∈Nat.primesLE N ∧
      p ≡ u [MOD m] ∧ q ≡ v [MOD m] ∧ p+q≤N := by
  change (p,q) ∈ ((primes_through m u 0 N ×ˢ primes_through m v 0 N).filter _) ↔ _
  simp only [primes_through,Finset.mem_filter,Finset.mem_product,Finset.mem_range,
    Nat.lt_succ_iff,Nat.mem_primesLE]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.1.1.2.1⟩,⟨h.1.2.1,h.1.2.2.1⟩,h.1.1.2.2.1,h.1.2.2.2.1,h.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.1.2,h.2.2.1,h.1.2.pos⟩,
      ⟨h.2.1.1,h.2.1.2,h.2.2.2.1,h.2.1.2.pos⟩⟩,h.2.2.2.2⟩⟩

private lemma mem_residues {m a u v : ℕ} : (u,v)∈pairResidues m a ↔
    u<2*m ∧ v<2*m ∧ u.Coprime (2*m) ∧ v.Coprime (2*m) ∧ u+v ≡ 2*a+2 [MOD 2*m] := by
  change (u,v)∈((Finset.range (2*m) ×ˢ Finset.range (2*m)).filter _) ↔ _
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  tauto

theorem reducedPairs_by_residue (m a X : ℕ) (hm : 0 < m) :
    (reducedPairs m a X).card =
      ∑ r∈pairResidues m a,(pairTriangle (2*m) r.1 r.2 (2*X+2)).card := by
  let M := 2*m
  let N := 2*X+2
  have hM : 0 < M := by dsimp [M];omega
  let cell (r : ℕ×ℕ) := pairTriangle M r.1 r.2 N
  have he : reducedPairs m a X = (pairResidues m a).biUnion cell := by
    ext ⟨p,q⟩
    constructor
    · intro h
      obtain ⟨ha,hpc,hqc⟩ := Finset.mem_filter.1 h
      obtain ⟨hprod,hle,hs⟩ := Finset.mem_filter.1 ha
      obtain ⟨hp,hq⟩ := Finset.mem_product.1 hprod
      have h1 : p ≡ p%M [MOD M] := Nat.mod_modEq .. |>.symm
      have h2 : q ≡ q%M [MOD M] := Nat.mod_modEq .. |>.symm
      refine Finset.mem_biUnion.2 ⟨(p%M,q%M),mem_residues.2 ⟨Nat.mod_lt _ hM,Nat.mod_lt _ hM,
        h1.gcd_eq.symm.trans hpc,h2.gcd_eq.symm.trans hqc,(h1.add h2).symm.trans hs⟩,
        mem_cell.2 ⟨hp,hq,h1,h2,hle⟩⟩
    · intro h
      obtain ⟨⟨u,v⟩,hr,hpq⟩ := Finset.mem_biUnion.1 h
      obtain ⟨_,_,huc,hvc,hs⟩ := mem_residues.1 hr
      obtain ⟨hp,hq,hpu,hqv,hle⟩ := mem_cell.1 hpq
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp,hq⟩,hle,(hpu.add hqv).trans hs⟩,
        hpu.gcd_eq.trans huc,hqv.gcd_eq.trans hvc⟩
  rw [he,Finset.card_biUnion]
  rintro ⟨u,v⟩ hu ⟨u',v'⟩ hv hne
  apply Finset.disjoint_left.2
  rintro ⟨p,q⟩ h h'
  obtain ⟨_,_,he,hf,_⟩ := mem_cell.1 h
  obtain ⟨_,_,he',hf',_⟩ := mem_cell.1 h'
  obtain ⟨hu1,hu2,_⟩ := mem_residues.1 hu
  obtain ⟨hv1,hv2,_⟩ := mem_residues.1 hv
  exact hne (Prod.ext ((he.symm.trans he').eq_of_lt_of_lt hu1 hv1)
    ((hf.symm.trans hf').eq_of_lt_of_lt hu2 hv2))

theorem pairResidues_nonempty (m a : ℕ) (hm : 0 < m) : (pairResidues m a).Nonempty := by
  obtain ⟨u,v,hu,hv,hs⟩ := even_unit_sum m a hm
  have hM : 0<2*m := by omega
  have h1 := Nat.mod_modEq u (2*m)
  have h2 := Nat.mod_modEq v (2*m)
  exact ⟨(u%(2*m),v%(2*m)),mem_residues.2 ⟨Nat.mod_lt _ hM,Nat.mod_lt _ hM,h1.gcd_eq.trans hu,
    h2.gcd_eq.trans hv,(h1.add h2).trans hs⟩⟩

theorem pairResidues_one (a : ℕ) : pairResidues 1 a = {(1,1)} := by
  ext ⟨u,v⟩
  rw [mem_residues,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨hu,hv,huc,hvc,_⟩
    norm_num at hu hv huc hvc
    have hu0 : u ≠ 0 := by rintro rfl; norm_num at huc
    have hv0 : v ≠ 0 := by rintro rfl; norm_num at hvc
    omega
  · rintro ⟨rfl,rfl⟩
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
    change (1+1)%2=(2*a+2)%2
    omega

end A399669
#print axioms A399669.reducedPairs_by_residue
#print axioms A399669.pairResidues_nonempty
