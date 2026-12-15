import Target

open Finset
open scoped BigOperators

private def square (a b c d : Fin 3) : Prop :=
  [((b.val : ℤ) - (a.val : ℤ)),
    ((d.val : ℤ) - (b.val : ℤ)),
    ((c.val : ℤ) - (d.val : ℤ)),
    ((a.val : ℤ) - (c.val : ℤ))].Pairwise (· ≠ ·)

private instance squareDec (a b c d : Fin 3) : Decidable (square a b c d) := by
  unfold square
  infer_instance

private abbrev Row (k : ℕ) := Fin (k + 1) → Fin 3

private def compatible {k : ℕ} (r s : Row k) : Prop :=
  ∀ j : Fin k, square (r j.castSucc) (r j.succ) (s j.castSucc) (s j.succ)

private theorem square_symm :
    ∀ (a b c d : Fin 3), square a b c d → square c d a b := by decide

private theorem next_unique :
    ∀ (a b c d e : Fin 3), square a b c d → square a b c e → d = e := by decide

private theorem compatible_symm {k : ℕ} {r s : Row k}
    (h : compatible r s) : compatible s r := fun j => square_symm _ _ _ _ (h j)

private theorem nextRow_inj {k : ℕ} {r s t : Row k}
    (hs : compatible r s) (ht : compatible r t) (h : s 0 = t 0) : s = t := by
  funext j
  induction j using Fin.induction with
  | zero => exact h
  | succ j ih =>
    exact next_unique _ _ _ _ _ (hs j) (by simpa only [ih] using ht j)

private def firstPairs (a b : Fin 3) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun pair => square a b pair.1 pair.2)

private def extreme (a b : Fin 3) : Prop := (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

private instance extremeDec (a b : Fin 3) : Decidable (extreme a b) := by
  unfold extreme
  infer_instance

private theorem firstPairs_card :
    ∀ (a b : Fin 3), (firstPairs a b).card ≤ 2 := by decide

private theorem extreme_of_firstPairs_card :
    ∀ (a b : Fin 3), 2 ≤ (firstPairs a b).card → extreme a b := by decide

private theorem extreme_neighbor :
    ∀ (a b c d : Fin 3), extreme a b → square a b c d → ¬ extreme c d := by decide

private theorem one_pair_degree :
    ∀ (a b c d : Fin 3), square a b c d →
      (firstPairs a b).card = 2 ∨ (firstPairs c d).card = 2 := by decide

private noncomputable def neighbors {k : ℕ} (r : Row k) : Finset (Row k) :=
  open Classical in Finset.univ.filter (compatible r)

private theorem mem_neighbors {k : ℕ} {r s : Row k} :
    s ∈ neighbors r ↔ compatible r s := by
  classical
  simp [neighbors]

private theorem neighbor_symm {k : ℕ} {r s : Row k}
    (h : s ∈ neighbors r) : r ∈ neighbors s :=
  mem_neighbors.mpr (compatible_symm (mem_neighbors.mp h))

private def headPair {k : ℕ} (r : Row (k + 1)) : Fin 3 × Fin 3 := (r 0, r 1)

private theorem degree_bound_by_first {k : ℕ} (r : Row (k + 1)) :
    (neighbors r).card ≤ (firstPairs (headPair r).1 (headPair r).2).card := by
  apply Finset.card_le_card_of_injOn headPair
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_neighbors.mp hs) 0⟩
  · intro s hs t ht h
    exact nextRow_inj (mem_neighbors.mp hs) (mem_neighbors.mp ht) (congrArg Prod.fst h)

private theorem degree_le_two {k : ℕ} (r : Row (k + 1)) : (neighbors r).card ≤ 2 :=
  (degree_bound_by_first r).trans (firstPairs_card _ _)

private theorem neighbors_of_two {k : ℕ} {r s : Row (k + 1)} (hr : (neighbors r).card = 2)
    (hs : s ∈ neighbors r) : neighbors s = {r} := by
  have he := extreme_of_firstPairs_card _ _ (hr ▸ degree_bound_by_first r)
  have hsq : square (headPair r).1 (headPair r).2 (headPair s).1 (headPair s).2 :=
    (mem_neighbors.mp hs) 0
  have hne := extreme_neighbor _ _ _ _ he hsq
  have hle : (neighbors s).card ≤ 1 := by
    by_contra! h
    exact hne (extreme_of_firstPairs_card _ _ (h.trans_le (degree_bound_by_first s)))
  have hrmem := neighbor_symm hs
  ext t
  constructor
  · intro ht
    exact Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp hle ht hrmem)
  · intro ht
    rwa [Finset.mem_singleton.mp ht]

private theorem degree_one_width (r : Row 1) :
    (neighbors r).card = (firstPairs (headPair r).1 (headPair r).2).card := by
  apply le_antisymm (degree_bound_by_first r)
  apply Finset.card_le_card_of_injOn (fun p : Fin 3 × Fin 3 => ![p.1, p.2])
  · intro p hp
    have hs := (Finset.mem_filter.mp hp).2
    apply mem_neighbors.mpr
    intro j
    have hj : j = 0 := by ext; omega
    subst j
    exact hs
  · intro p _ q _ hp
    exact Prod.ext (congrFun hp 0) (congrFun hp 1)

private theorem edge_has_center_at_one {r s : Row 1} (hs : s ∈ neighbors r) :
    (neighbors r).card = 2 ∨ (neighbors s).card = 2 := by
  rw [degree_one_width r, degree_one_width s]
  exact one_pair_degree _ _ _ _ ((mem_neighbors.mp hs) 0)

private noncomputable def countWalks {k : ℕ} (n : ℕ) (r : Row k) : ℕ :=
  Nat.card {x : Fin n → Row k // List.IsChain compatible (r :: List.ofFn x)}

private noncomputable def consWalkEquiv {k : ℕ} (n : ℕ) (r : Row k) :
    {x : Fin (n + 1) → Row k // List.IsChain compatible (r :: List.ofFn x)} ≃
    Σ s : {s : Row k // compatible r s},
      {x : Fin n → Row k // List.IsChain compatible (s.val :: List.ofFn x)} := by
  let e := (Fin.consEquiv (fun _ : Fin (n + 1) => Row k)).symm.trans
    (Equiv.sigmaEquivProd (Row k) (Fin n → Row k)).symm
  refine (e.subtypeEquiv (q := fun c => compatible r c.1 ∧
    List.IsChain compatible (c.1 :: List.ofFn c.2)) ?_).trans (Equiv.subtypeSigmaEquivSigma
      (p := compatible r) (q := fun s x => List.IsChain compatible (s :: List.ofFn x)))
  intro x
  change List.IsChain compatible (r :: List.ofFn x) ↔
    compatible r (x 0) ∧ List.IsChain compatible (x 0 :: List.ofFn (Fin.tail x))
  rw [List.ofFn_succ, List.isChain_cons_cons]
  rfl

private theorem countWalks_zero {k : ℕ} (r : Row k) : countWalks 0 r = 1 := by
  let : Unique {x : Fin 0 → Row k // List.IsChain compatible (r :: List.ofFn x)} :=
    uniqueOfSubsingleton ⟨Fin.elim0, by simp⟩
  exact Nat.card_unique

private theorem countWalks_succ {k : ℕ} (n : ℕ) (r : Row k) :
    countWalks (n + 1) r = ∑ s ∈ neighbors r, countWalks n s := by
  classical
  rw [countWalks, Nat.card_congr (consWalkEquiv n r), Nat.card_sigma]
  exact (Finset.sum_subtype (neighbors r) (fun _ => mem_neighbors) (countWalks n)).symm

private def validArray {n k : ℕ} (x : Matrix (Fin (n + 1)) (Fin (k + 1)) (Fin 3)) : Prop :=
  ∀ i : Fin n, compatible (x i.castSucc) (x i.succ)

private theorem array_chain {n k : ℕ} (x : Matrix (Fin (n + 1)) (Fin (k + 1)) (Fin 3)) :
    validArray x ↔ List.IsChain compatible (List.ofFn (fun i : Fin (n + 1) => (x i : Row k))) := by
  rw [List.isChain_ofFn]
  constructor
  · intro h i hi
    exact h ⟨i, by omega⟩
  · intro h i
    exact h i.val (by omega)

private noncomputable def arrayWalkEquiv (n k : ℕ) :
    {x : Matrix (Fin (n + 1)) (Fin (k + 1)) (Fin 3) // validArray x} ≃
    Σ r : Row k, {x : Fin n → Row k // List.IsChain compatible (r :: List.ofFn x)} := by
  refine ((Fin.consEquiv (fun _ : Fin (n + 1) => Row k)).symm.subtypeEquiv
    (q := fun c => List.IsChain compatible (c.1 :: List.ofFn c.2)) ?_).trans
    (Equiv.subtypeProdEquivSigmaSubtype (fun r x => List.IsChain compatible (r :: List.ofFn x)))
  intro x
  change validArray x ↔ List.IsChain compatible (x 0 :: List.ofFn (Fin.tail x))
  exact (array_chain (n := n) (k := k)
    (show Matrix (Fin (n + 1)) (Fin (k + 1)) (Fin 3) from x)).trans (by
      rw [List.ofFn_succ]
      rfl)

private theorem array_card (n k : ℕ) :
    Nat.card {x : Matrix (Fin (n + 1)) (Fin (k + 1)) (Fin 3) // validArray x} =
      ∑ r : Row k, countWalks n r :=
  (Nat.card_congr (arrayWalkEquiv n k)).trans Nat.card_sigma

private noncomputable def singleEdge {k : ℕ} (r : Row k) : ℕ :=
  open Classical in
  if ∃ s, neighbors r = {s} ∧ neighbors s = {r} then 1 else 0

private theorem center_two_steps {k n : ℕ} {r : Row (k + 1)} (hr : (neighbors r).card = 2) :
    countWalks (n + 2) r = 2 * countWalks n r := by
  classical
  rw [show n + 2 = (n + 1) + 1 by omega, countWalks_succ]
  calc
    ∑ s ∈ neighbors r, countWalks (n + 1) s =
        ∑ _s ∈ neighbors r, countWalks n r := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [countWalks_succ, neighbors_of_two hr hs, Finset.sum_singleton]
    _ = _ := by simp [hr]

private theorem paired_step {k : ℕ} {r s : Row k} (hr : neighbors r = {s})
    (hs : neighbors s = {r}) (n : ℕ) :
    countWalks n r = 1 ∧ countWalks n s = 1 := by
  induction n with
  | zero => simp [countWalks_zero]
  | succ n ih =>
    rw [countWalks_succ, countWalks_succ, hr, hs, Finset.sum_singleton, Finset.sum_singleton]
    exact ih.symm

private theorem two_step_count {k : ℕ} (r : Row (k + 1)) (n : ℕ) :
    countWalks (n + 3) r + singleEdge r = 2 * countWalks (n + 1) r := by
  classical
  by_cases hr : neighbors r = ∅
  · rw [show n + 3 = (n + 2) + 1 by omega, countWalks_succ, countWalks_succ]
    simp [singleEdge, hr]
  · by_cases htwo : (neighbors r).card = 2
    · have hnot : ¬ ∃ s, neighbors r = {s} ∧ neighbors s = {r} := by
        rintro ⟨s, he, _⟩
        simp [he] at htwo
      simpa [singleEdge, hnot] using
        (center_two_steps (n := n + 1) htwo)
    · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hr)
      have hle := degree_le_two r
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (by omega : (neighbors r).card = 1)
      have hsMem : s ∈ neighbors r := by simp [hs]
      by_cases hst : (neighbors s).card = 2
      · have hnot : ¬ ∃ t, neighbors r = {t} ∧ neighbors t = {r} := by
          rintro ⟨t, ht, hu⟩
          have he : s = t := Finset.mem_singleton.mp (ht ▸ hsMem)
          subst t
          simp [hu] at hst
        rw [show n + 3 = (n + 2) + 1 by omega, countWalks_succ (n + 2),
          countWalks_succ n, hs, Finset.sum_singleton, Finset.sum_singleton]
        simpa [singleEdge, hnot] using (center_two_steps (n := n) hst)
      · have hmem := neighbor_symm hsMem
        have hpos := Finset.card_pos.mpr ⟨r, hmem⟩
        have hle := degree_le_two s
        have hs' : neighbors s = {r} := by
          obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (by omega : (neighbors s).card = 1)
          have hrt : r = t := Finset.mem_singleton.mp (ht ▸ hmem)
          simpa [hrt] using ht
        rw [(paired_step hs hs' (n + 3)).1, (paired_step hs hs' (n + 1)).1]
        simp [singleEdge, show ∃ t, neighbors r = {t} ∧ neighbors t = {r} from ⟨s, hs, hs'⟩]

private theorem no_single_at_one (r : Row 1) : singleEdge r = 0 := by
  classical
  unfold singleEdge
  apply ite_eq_right
  rintro ⟨s, hr, hs⟩
  have hm : s ∈ neighbors r := by simp [hr]
  simpa [hr, hs] using edge_has_center_at_one hm

private noncomputable def tableEntry (n k : ℕ) : ℚ :=
  (Nat.card {x : Matrix (Fin (n + 1)) (Fin (k + 1)) (Fin 3) // validArray x} : ℚ) / 4

private noncomputable def edgeOffset (k : ℕ) : ℚ :=
  (∑ r : Row k, (singleEdge r : ℚ)) / 4

private theorem table_lag_two (n k : ℕ) :
    tableEntry (n + 3) (k + 1) + edgeOffset (k + 1) = 2 * tableEntry (n + 1) (k + 1) := by
  have h (r : Row (k + 1)) :
      (countWalks (n + 3) r : ℚ) + (singleEdge r : ℚ) = 2 * (countWalks (n + 1) r : ℚ) := by
    exact_mod_cast two_step_count r n
  unfold tableEntry edgeOffset
  simp only [array_card, Nat.cast_sum]
  rw [← add_div, ← Finset.sum_add_distrib, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun r _ => h r)

theorem wishpool_solution : wishpool_target_prop := by
  change (∀ m : ℕ, tableEntry (m + 3) 1 = 2 * tableEntry (m + 1) 1) ∧
    ∀ k : ℕ, 2 ≤ k → k ≤ 7 → ∀ m : ℕ,
      tableEntry (m + 4) k = tableEntry (m + 3) k +
        2 * tableEntry (m + 2) k - 2 * tableEntry (m + 1) k
  constructor
  · intro m
    simpa [edgeOffset, no_single_at_one] using table_lag_two m 0
  · intro k hk _ m
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h0 := table_lag_two m j
    have h1 := table_lag_two (m + 1) j
    have h2 : m + 1 + 3 = m + 4 := by omega
    have h3 : m + 1 + 1 = m + 2 := by omega
    rw [h2, h3] at h1
    linarith
