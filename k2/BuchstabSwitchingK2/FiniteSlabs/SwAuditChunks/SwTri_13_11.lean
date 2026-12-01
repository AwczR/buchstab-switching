import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_66 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 66).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 66).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 66).take 1)) = true := by decide +kernel
theorem swCC_13_66 : ∀ c ∈ ((chunk13.certs.drop 66).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_66).1).1
theorem swF1_13_66 : ∀ c ∈ ((chunk13.certs.drop 66).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_66).1).2
theorem swF1R_13_66 : ∀ c ∈ ((chunk13.certs.drop 66).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_66).2

private theorem t_67 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 67).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 67).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 67).take 1)) = true := by decide +kernel
theorem swCC_13_67 : ∀ c ∈ ((chunk13.certs.drop 67).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_67).1).1
theorem swF1_13_67 : ∀ c ∈ ((chunk13.certs.drop 67).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_67).1).2
theorem swF1R_13_67 : ∀ c ∈ ((chunk13.certs.drop 67).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_67).2

private theorem t_68 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 68).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 68).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 68).take 1)) = true := by decide +kernel
theorem swCC_13_68 : ∀ c ∈ ((chunk13.certs.drop 68).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_68).1).1
theorem swF1_13_68 : ∀ c ∈ ((chunk13.certs.drop 68).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_68).1).2
theorem swF1R_13_68 : ∀ c ∈ ((chunk13.certs.drop 68).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_68).2

private theorem t_69 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 69).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 69).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 69).take 1)) = true := by decide +kernel
theorem swCC_13_69 : ∀ c ∈ ((chunk13.certs.drop 69).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_69).1).1
theorem swF1_13_69 : ∀ c ∈ ((chunk13.certs.drop 69).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_69).1).2
theorem swF1R_13_69 : ∀ c ∈ ((chunk13.certs.drop 69).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_69).2

private theorem t_70 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 70).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 70).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 70).take 1)) = true := by decide +kernel
theorem swCC_13_70 : ∀ c ∈ ((chunk13.certs.drop 70).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_70).1).1
theorem swF1_13_70 : ∀ c ∈ ((chunk13.certs.drop 70).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_70).1).2
theorem swF1R_13_70 : ∀ c ∈ ((chunk13.certs.drop 70).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_70).2

private theorem t_71 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 71).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 71).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 71).take 1)) = true := by decide +kernel
theorem swCC_13_71 : ∀ c ∈ ((chunk13.certs.drop 71).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_71).1).1
theorem swF1_13_71 : ∀ c ∈ ((chunk13.certs.drop 71).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_71).1).2
theorem swF1R_13_71 : ∀ c ∈ ((chunk13.certs.drop 71).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_71).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
