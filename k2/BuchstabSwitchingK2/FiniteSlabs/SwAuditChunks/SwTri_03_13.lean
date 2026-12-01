import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_78 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 78).take 1) ((missIds_03.drop 78).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 78).take 1)) = true := by decide +kernel
theorem swCC_03_78 : ∀ c ∈ ((chunk03.certs.drop 78).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_78).1
theorem swF1R_03_78 : ∀ c ∈ ((chunk03.certs.drop 78).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_78).2

private theorem t_79 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 79).take 1) ((missIds_03.drop 79).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 79).take 1)) = true := by decide +kernel
theorem swCC_03_79 : ∀ c ∈ ((chunk03.certs.drop 79).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_79).1
theorem swF1R_03_79 : ∀ c ∈ ((chunk03.certs.drop 79).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_79).2

private theorem t_80 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 80).take 1) ((missIds_03.drop 80).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 80).take 1)) = true := by decide +kernel
theorem swCC_03_80 : ∀ c ∈ ((chunk03.certs.drop 80).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_80).1
theorem swF1R_03_80 : ∀ c ∈ ((chunk03.certs.drop 80).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_80).2

private theorem t_81 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 81).take 1) ((missIds_03.drop 81).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 81).take 1)) = true := by decide +kernel
theorem swCC_03_81 : ∀ c ∈ ((chunk03.certs.drop 81).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_81).1
theorem swF1R_03_81 : ∀ c ∈ ((chunk03.certs.drop 81).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_81).2

private theorem t_82 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 82).take 1) ((missIds_03.drop 82).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 82).take 1)) = true := by decide +kernel
theorem swCC_03_82 : ∀ c ∈ ((chunk03.certs.drop 82).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_82).1
theorem swF1R_03_82 : ∀ c ∈ ((chunk03.certs.drop 82).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_82).2

private theorem t_83 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 83).take 1) ((missIds_03.drop 83).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 83).take 1)) = true := by decide +kernel
theorem swCC_03_83 : ∀ c ∈ ((chunk03.certs.drop 83).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_83).1
theorem swF1R_03_83 : ∀ c ∈ ((chunk03.certs.drop 83).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_83).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
