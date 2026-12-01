import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_84 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 84).take 1) ((missIds_03.drop 84).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 84).take 1)) = true := by decide +kernel
theorem swCC_03_84 : ∀ c ∈ ((chunk03.certs.drop 84).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_84).1
theorem swF1R_03_84 : ∀ c ∈ ((chunk03.certs.drop 84).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_84).2

private theorem t_85 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 85).take 1) ((missIds_03.drop 85).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 85).take 1)) = true := by decide +kernel
theorem swCC_03_85 : ∀ c ∈ ((chunk03.certs.drop 85).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_85).1
theorem swF1R_03_85 : ∀ c ∈ ((chunk03.certs.drop 85).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_85).2

private theorem t_86 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 86).take 1) ((missIds_03.drop 86).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 86).take 1)) = true := by decide +kernel
theorem swCC_03_86 : ∀ c ∈ ((chunk03.certs.drop 86).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_86).1
theorem swF1R_03_86 : ∀ c ∈ ((chunk03.certs.drop 86).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_86).2

private theorem t_87 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 87).take 1) ((missIds_03.drop 87).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 87).take 1)) = true := by decide +kernel
theorem swCC_03_87 : ∀ c ∈ ((chunk03.certs.drop 87).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_87).1
theorem swF1R_03_87 : ∀ c ∈ ((chunk03.certs.drop 87).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_87).2

private theorem t_88 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 88).take 1) ((missIds_03.drop 88).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 88).take 1)) = true := by decide +kernel
theorem swCC_03_88 : ∀ c ∈ ((chunk03.certs.drop 88).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_88).1
theorem swF1R_03_88 : ∀ c ∈ ((chunk03.certs.drop 88).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_88).2

private theorem t_89 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 89).take 1) ((missIds_03.drop 89).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 89).take 1)) = true := by decide +kernel
theorem swCC_03_89 : ∀ c ∈ ((chunk03.certs.drop 89).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_89).1
theorem swF1R_03_89 : ∀ c ∈ ((chunk03.certs.drop 89).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_89).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
