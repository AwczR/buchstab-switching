import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_60 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 60).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 60).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 60).take 1)) = true := by decide +kernel
theorem swCC_16_60 : ∀ c ∈ ((chunk16.certs.drop 60).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_60).1).1
theorem swF1_16_60 : ∀ c ∈ ((chunk16.certs.drop 60).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_60).1).2
theorem swF1R_16_60 : ∀ c ∈ ((chunk16.certs.drop 60).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_60).2

private theorem t_61 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 61).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 61).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 61).take 1)) = true := by decide +kernel
theorem swCC_16_61 : ∀ c ∈ ((chunk16.certs.drop 61).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_61).1).1
theorem swF1_16_61 : ∀ c ∈ ((chunk16.certs.drop 61).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_61).1).2
theorem swF1R_16_61 : ∀ c ∈ ((chunk16.certs.drop 61).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_61).2

private theorem t_62 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 62).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 62).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 62).take 1)) = true := by decide +kernel
theorem swCC_16_62 : ∀ c ∈ ((chunk16.certs.drop 62).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_62).1).1
theorem swF1_16_62 : ∀ c ∈ ((chunk16.certs.drop 62).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_62).1).2
theorem swF1R_16_62 : ∀ c ∈ ((chunk16.certs.drop 62).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_62).2

private theorem t_63 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 63).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 63).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 63).take 1)) = true := by decide +kernel
theorem swCC_16_63 : ∀ c ∈ ((chunk16.certs.drop 63).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_63).1).1
theorem swF1_16_63 : ∀ c ∈ ((chunk16.certs.drop 63).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_63).1).2
theorem swF1R_16_63 : ∀ c ∈ ((chunk16.certs.drop 63).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_63).2

private theorem t_64 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 64).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 64).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 64).take 1)) = true := by decide +kernel
theorem swCC_16_64 : ∀ c ∈ ((chunk16.certs.drop 64).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_64).1).1
theorem swF1_16_64 : ∀ c ∈ ((chunk16.certs.drop 64).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_64).1).2
theorem swF1R_16_64 : ∀ c ∈ ((chunk16.certs.drop 64).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_64).2

private theorem t_65 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 65).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 65).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 65).take 1)) = true := by decide +kernel
theorem swCC_16_65 : ∀ c ∈ ((chunk16.certs.drop 65).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_65).1).1
theorem swF1_16_65 : ∀ c ∈ ((chunk16.certs.drop 65).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_65).1).2
theorem swF1R_16_65 : ∀ c ∈ ((chunk16.certs.drop 65).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_65).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
