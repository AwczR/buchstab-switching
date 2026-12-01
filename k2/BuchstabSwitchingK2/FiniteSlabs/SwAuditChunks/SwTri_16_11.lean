import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_66 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 66).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 66).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 66).take 1)) = true := by decide +kernel
theorem swCC_16_66 : ∀ c ∈ ((chunk16.certs.drop 66).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_66).1).1
theorem swF1_16_66 : ∀ c ∈ ((chunk16.certs.drop 66).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_66).1).2
theorem swF1R_16_66 : ∀ c ∈ ((chunk16.certs.drop 66).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_66).2

private theorem t_67 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 67).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 67).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 67).take 1)) = true := by decide +kernel
theorem swCC_16_67 : ∀ c ∈ ((chunk16.certs.drop 67).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_67).1).1
theorem swF1_16_67 : ∀ c ∈ ((chunk16.certs.drop 67).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_67).1).2
theorem swF1R_16_67 : ∀ c ∈ ((chunk16.certs.drop 67).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_67).2

private theorem t_68 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 68).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 68).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 68).take 1)) = true := by decide +kernel
theorem swCC_16_68 : ∀ c ∈ ((chunk16.certs.drop 68).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_68).1).1
theorem swF1_16_68 : ∀ c ∈ ((chunk16.certs.drop 68).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_68).1).2
theorem swF1R_16_68 : ∀ c ∈ ((chunk16.certs.drop 68).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_68).2

private theorem t_69 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 69).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 69).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 69).take 1)) = true := by decide +kernel
theorem swCC_16_69 : ∀ c ∈ ((chunk16.certs.drop 69).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_69).1).1
theorem swF1_16_69 : ∀ c ∈ ((chunk16.certs.drop 69).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_69).1).2
theorem swF1R_16_69 : ∀ c ∈ ((chunk16.certs.drop 69).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_69).2

private theorem t_70 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 70).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 70).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 70).take 1)) = true := by decide +kernel
theorem swCC_16_70 : ∀ c ∈ ((chunk16.certs.drop 70).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_70).1).1
theorem swF1_16_70 : ∀ c ∈ ((chunk16.certs.drop 70).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_70).1).2
theorem swF1R_16_70 : ∀ c ∈ ((chunk16.certs.drop 70).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_70).2

private theorem t_71 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 71).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 71).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 71).take 1)) = true := by decide +kernel
theorem swCC_16_71 : ∀ c ∈ ((chunk16.certs.drop 71).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_71).1).1
theorem swF1_16_71 : ∀ c ∈ ((chunk16.certs.drop 71).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_71).1).2
theorem swF1R_16_71 : ∀ c ∈ ((chunk16.certs.drop 71).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_71).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
