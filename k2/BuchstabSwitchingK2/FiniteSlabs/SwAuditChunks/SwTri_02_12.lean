import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_72 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 72).take 1) ((missIds_02.drop 72).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 72).take 1)) = true := by decide +kernel
theorem swCC_02_72 : ∀ c ∈ ((chunk02.certs.drop 72).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_72).1
theorem swF1R_02_72 : ∀ c ∈ ((chunk02.certs.drop 72).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_72).2

private theorem t_73 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 73).take 1) ((missIds_02.drop 73).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 73).take 1)) = true := by decide +kernel
theorem swCC_02_73 : ∀ c ∈ ((chunk02.certs.drop 73).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_73).1
theorem swF1R_02_73 : ∀ c ∈ ((chunk02.certs.drop 73).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_73).2

private theorem t_74 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 74).take 1) ((missIds_02.drop 74).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 74).take 1)) = true := by decide +kernel
theorem swCC_02_74 : ∀ c ∈ ((chunk02.certs.drop 74).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_74).1
theorem swF1R_02_74 : ∀ c ∈ ((chunk02.certs.drop 74).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_74).2

private theorem t_75 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 75).take 1) ((missIds_02.drop 75).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 75).take 1)) = true := by decide +kernel
theorem swCC_02_75 : ∀ c ∈ ((chunk02.certs.drop 75).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_75).1
theorem swF1R_02_75 : ∀ c ∈ ((chunk02.certs.drop 75).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_75).2

private theorem t_76 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 76).take 1) ((missIds_02.drop 76).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 76).take 1)) = true := by decide +kernel
theorem swCC_02_76 : ∀ c ∈ ((chunk02.certs.drop 76).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_76).1
theorem swF1R_02_76 : ∀ c ∈ ((chunk02.certs.drop 76).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_76).2

private theorem t_77 : (checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 77).take 1) ((missIds_02.drop 77).take 1) && checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 77).take 1)) = true := by decide +kernel
theorem swCC_02_77 : ∀ c ∈ ((chunk02.certs.drop 77).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_77).1
theorem swF1R_02_77 : ∀ c ∈ ((chunk02.certs.drop 77).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_77).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
