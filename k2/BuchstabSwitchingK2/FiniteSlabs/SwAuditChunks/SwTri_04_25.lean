import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_150 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 150).take 1) ((missIds_04.drop 150).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 150).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 150).take 1)) = true := by decide +kernel
theorem swCC_04_150 : ∀ c ∈ ((chunk04.certs.drop 150).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_150).1).1
theorem swF1_04_150 : ∀ c ∈ ((chunk04.certs.drop 150).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_150).1).2
theorem swF1R_04_150 : ∀ c ∈ ((chunk04.certs.drop 150).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_150).2

private theorem t_151 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 151).take 1) ((missIds_04.drop 151).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 151).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 151).take 1)) = true := by decide +kernel
theorem swCC_04_151 : ∀ c ∈ ((chunk04.certs.drop 151).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_151).1).1
theorem swF1_04_151 : ∀ c ∈ ((chunk04.certs.drop 151).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_151).1).2
theorem swF1R_04_151 : ∀ c ∈ ((chunk04.certs.drop 151).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_151).2

private theorem t_152 : (checkCellSlice inv128Val 4 32 16 ((chunk04.certs.drop 152).take 1) ((missIds_04.drop 152).take 1) && checkCellF1Slice inv128Val 4 32 16 ((chunk04.certs.drop 152).take 1) && checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 152).take 1)) = true := by decide +kernel
theorem swCC_04_152 : ∀ c ∈ ((chunk04.certs.drop 152).take 1), CellCheckValid inv128Val 4 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_152).1).1
theorem swF1_04_152 : ∀ c ∈ ((chunk04.certs.drop 152).take 1), CellSmoothedF1Valid inv128Val 4 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_152).1).2
theorem swF1R_04_152 : ∀ c ∈ ((chunk04.certs.drop 152).take 1), CellSmoothedF1RoundedValid inv128Val 4 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_152).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
