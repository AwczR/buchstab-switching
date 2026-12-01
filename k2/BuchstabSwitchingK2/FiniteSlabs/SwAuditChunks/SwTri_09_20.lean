import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk09

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_120 : (checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 120).take 1) ((missIds_09.drop 120).take 1) && checkCellF1Slice inv128Val 9 16 16 ((chunk09.certs.drop 120).take 1) && checkCellF1RoundedSlice inv128Val 9 16 16 ((chunk09.certs.drop 120).take 1)) = true := by decide +kernel
theorem swCC_09_120 : ∀ c ∈ ((chunk09.certs.drop 120).take 1), CellCheckValid inv128Val 9 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_120).1).1
theorem swF1_09_120 : ∀ c ∈ ((chunk09.certs.drop 120).take 1), CellSmoothedF1Valid inv128Val 9 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_120).1).2
theorem swF1R_09_120 : ∀ c ∈ ((chunk09.certs.drop 120).take 1), CellSmoothedF1RoundedValid inv128Val 9 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_120).2

private theorem t_121 : (checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 121).take 1) ((missIds_09.drop 121).take 1) && checkCellF1Slice inv128Val 9 16 16 ((chunk09.certs.drop 121).take 1) && checkCellF1RoundedSlice inv128Val 9 16 16 ((chunk09.certs.drop 121).take 1)) = true := by decide +kernel
theorem swCC_09_121 : ∀ c ∈ ((chunk09.certs.drop 121).take 1), CellCheckValid inv128Val 9 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_121).1).1
theorem swF1_09_121 : ∀ c ∈ ((chunk09.certs.drop 121).take 1), CellSmoothedF1Valid inv128Val 9 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_121).1).2
theorem swF1R_09_121 : ∀ c ∈ ((chunk09.certs.drop 121).take 1), CellSmoothedF1RoundedValid inv128Val 9 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_121).2

private theorem t_122 : (checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 122).take 1) ((missIds_09.drop 122).take 1) && checkCellF1Slice inv128Val 9 16 16 ((chunk09.certs.drop 122).take 1) && checkCellF1RoundedSlice inv128Val 9 16 16 ((chunk09.certs.drop 122).take 1)) = true := by decide +kernel
theorem swCC_09_122 : ∀ c ∈ ((chunk09.certs.drop 122).take 1), CellCheckValid inv128Val 9 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_122).1).1
theorem swF1_09_122 : ∀ c ∈ ((chunk09.certs.drop 122).take 1), CellSmoothedF1Valid inv128Val 9 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_122).1).2
theorem swF1R_09_122 : ∀ c ∈ ((chunk09.certs.drop 122).take 1), CellSmoothedF1RoundedValid inv128Val 9 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_122).2

private theorem t_123 : (checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 123).take 1) ((missIds_09.drop 123).take 1) && checkCellF1Slice inv128Val 9 16 16 ((chunk09.certs.drop 123).take 1) && checkCellF1RoundedSlice inv128Val 9 16 16 ((chunk09.certs.drop 123).take 1)) = true := by decide +kernel
theorem swCC_09_123 : ∀ c ∈ ((chunk09.certs.drop 123).take 1), CellCheckValid inv128Val 9 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_123).1).1
theorem swF1_09_123 : ∀ c ∈ ((chunk09.certs.drop 123).take 1), CellSmoothedF1Valid inv128Val 9 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_123).1).2
theorem swF1R_09_123 : ∀ c ∈ ((chunk09.certs.drop 123).take 1), CellSmoothedF1RoundedValid inv128Val 9 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_123).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
