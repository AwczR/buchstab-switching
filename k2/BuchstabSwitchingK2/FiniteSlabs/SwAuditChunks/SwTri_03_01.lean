import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_6 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 6).take 1) ((missIds_03.drop 6).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 6).take 1)) = true := by decide +kernel
theorem swCC_03_6 : ∀ c ∈ ((chunk03.certs.drop 6).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_6).1
theorem swF1R_03_6 : ∀ c ∈ ((chunk03.certs.drop 6).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_6).2

private theorem t_7 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 7).take 1) ((missIds_03.drop 7).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 7).take 1)) = true := by decide +kernel
theorem swCC_03_7 : ∀ c ∈ ((chunk03.certs.drop 7).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_7).1
theorem swF1R_03_7 : ∀ c ∈ ((chunk03.certs.drop 7).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_7).2

private theorem t_8 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 8).take 1) ((missIds_03.drop 8).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 8).take 1)) = true := by decide +kernel
theorem swCC_03_8 : ∀ c ∈ ((chunk03.certs.drop 8).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_8).1
theorem swF1R_03_8 : ∀ c ∈ ((chunk03.certs.drop 8).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_8).2

private theorem t_9 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 9).take 1) ((missIds_03.drop 9).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 9).take 1)) = true := by decide +kernel
theorem swCC_03_9 : ∀ c ∈ ((chunk03.certs.drop 9).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_9).1
theorem swF1R_03_9 : ∀ c ∈ ((chunk03.certs.drop 9).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_9).2

private theorem t_10 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 10).take 1) ((missIds_03.drop 10).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 10).take 1)) = true := by decide +kernel
theorem swCC_03_10 : ∀ c ∈ ((chunk03.certs.drop 10).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_10).1
theorem swF1R_03_10 : ∀ c ∈ ((chunk03.certs.drop 10).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_10).2

private theorem t_11 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 11).take 1) ((missIds_03.drop 11).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 11).take 1)) = true := by decide +kernel
theorem swCC_03_11 : ∀ c ∈ ((chunk03.certs.drop 11).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_11).1
theorem swF1R_03_11 : ∀ c ∈ ((chunk03.certs.drop 11).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_11).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
