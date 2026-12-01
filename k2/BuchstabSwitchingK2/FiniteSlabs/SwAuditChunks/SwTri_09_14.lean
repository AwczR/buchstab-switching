import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk09

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_84 : (checkCellSlice inv128Val 9 32 16 ((chunk09.certs.drop 84).take 1) ((missIds_09.drop 84).take 1) && checkCellF1Slice inv128Val 9 32 16 ((chunk09.certs.drop 84).take 1) && checkCellF1RoundedSlice inv128Val 9 32 16 ((chunk09.certs.drop 84).take 1)) = true := by decide +kernel
theorem swCC_09_84 : ∀ c ∈ ((chunk09.certs.drop 84).take 1), CellCheckValid inv128Val 9 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_84).1).1
theorem swF1_09_84 : ∀ c ∈ ((chunk09.certs.drop 84).take 1), CellSmoothedF1Valid inv128Val 9 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_84).1).2
theorem swF1R_09_84 : ∀ c ∈ ((chunk09.certs.drop 84).take 1), CellSmoothedF1RoundedValid inv128Val 9 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_84).2

private theorem t_85 : (checkCellSlice inv128Val 9 32 16 ((chunk09.certs.drop 85).take 1) ((missIds_09.drop 85).take 1) && checkCellF1Slice inv128Val 9 32 16 ((chunk09.certs.drop 85).take 1) && checkCellF1RoundedSlice inv128Val 9 32 16 ((chunk09.certs.drop 85).take 1)) = true := by decide +kernel
theorem swCC_09_85 : ∀ c ∈ ((chunk09.certs.drop 85).take 1), CellCheckValid inv128Val 9 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_85).1).1
theorem swF1_09_85 : ∀ c ∈ ((chunk09.certs.drop 85).take 1), CellSmoothedF1Valid inv128Val 9 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_85).1).2
theorem swF1R_09_85 : ∀ c ∈ ((chunk09.certs.drop 85).take 1), CellSmoothedF1RoundedValid inv128Val 9 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_85).2

private theorem t_86 : (checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 86).take 1) ((missIds_09.drop 86).take 1) && checkCellF1Slice inv128Val 9 16 16 ((chunk09.certs.drop 86).take 1) && checkCellF1RoundedSlice inv128Val 9 16 16 ((chunk09.certs.drop 86).take 1)) = true := by decide +kernel
theorem swCC_09_86 : ∀ c ∈ ((chunk09.certs.drop 86).take 1), CellCheckValid inv128Val 9 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_86).1).1
theorem swF1_09_86 : ∀ c ∈ ((chunk09.certs.drop 86).take 1), CellSmoothedF1Valid inv128Val 9 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_86).1).2
theorem swF1R_09_86 : ∀ c ∈ ((chunk09.certs.drop 86).take 1), CellSmoothedF1RoundedValid inv128Val 9 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_86).2

private theorem t_87 : (checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 87).take 1) ((missIds_09.drop 87).take 1) && checkCellF1Slice inv128Val 9 16 16 ((chunk09.certs.drop 87).take 1) && checkCellF1RoundedSlice inv128Val 9 16 16 ((chunk09.certs.drop 87).take 1)) = true := by decide +kernel
theorem swCC_09_87 : ∀ c ∈ ((chunk09.certs.drop 87).take 1), CellCheckValid inv128Val 9 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_87).1).1
theorem swF1_09_87 : ∀ c ∈ ((chunk09.certs.drop 87).take 1), CellSmoothedF1Valid inv128Val 9 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_87).1).2
theorem swF1R_09_87 : ∀ c ∈ ((chunk09.certs.drop 87).take 1), CellSmoothedF1RoundedValid inv128Val 9 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_87).2

private theorem t_88 : (checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 88).take 1) ((missIds_09.drop 88).take 1) && checkCellF1Slice inv128Val 9 16 16 ((chunk09.certs.drop 88).take 1) && checkCellF1RoundedSlice inv128Val 9 16 16 ((chunk09.certs.drop 88).take 1)) = true := by decide +kernel
theorem swCC_09_88 : ∀ c ∈ ((chunk09.certs.drop 88).take 1), CellCheckValid inv128Val 9 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_88).1).1
theorem swF1_09_88 : ∀ c ∈ ((chunk09.certs.drop 88).take 1), CellSmoothedF1Valid inv128Val 9 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_88).1).2
theorem swF1R_09_88 : ∀ c ∈ ((chunk09.certs.drop 88).take 1), CellSmoothedF1RoundedValid inv128Val 9 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_88).2

private theorem t_89 : (checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 89).take 1) ((missIds_09.drop 89).take 1) && checkCellF1Slice inv128Val 9 16 16 ((chunk09.certs.drop 89).take 1) && checkCellF1RoundedSlice inv128Val 9 16 16 ((chunk09.certs.drop 89).take 1)) = true := by decide +kernel
theorem swCC_09_89 : ∀ c ∈ ((chunk09.certs.drop 89).take 1), CellCheckValid inv128Val 9 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_89).1).1
theorem swF1_09_89 : ∀ c ∈ ((chunk09.certs.drop 89).take 1), CellSmoothedF1Valid inv128Val 9 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_89).1).2
theorem swF1R_09_89 : ∀ c ∈ ((chunk09.certs.drop 89).take 1), CellSmoothedF1RoundedValid inv128Val 9 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_89).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
