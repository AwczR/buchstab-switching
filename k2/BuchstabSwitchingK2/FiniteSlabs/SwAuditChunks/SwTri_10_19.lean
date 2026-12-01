import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_114 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 114).take 1) ((missIds_10.drop 114).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 114).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 114).take 1)) = true := by decide +kernel
theorem swCC_10_114 : ∀ c ∈ ((chunk10.certs.drop 114).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_114).1).1
theorem swF1_10_114 : ∀ c ∈ ((chunk10.certs.drop 114).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_114).1).2
theorem swF1R_10_114 : ∀ c ∈ ((chunk10.certs.drop 114).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_114).2

private theorem t_115 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 115).take 1) ((missIds_10.drop 115).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 115).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 115).take 1)) = true := by decide +kernel
theorem swCC_10_115 : ∀ c ∈ ((chunk10.certs.drop 115).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_115).1).1
theorem swF1_10_115 : ∀ c ∈ ((chunk10.certs.drop 115).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_115).1).2
theorem swF1R_10_115 : ∀ c ∈ ((chunk10.certs.drop 115).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_115).2

private theorem t_116 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 116).take 1) ((missIds_10.drop 116).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 116).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 116).take 1)) = true := by decide +kernel
theorem swCC_10_116 : ∀ c ∈ ((chunk10.certs.drop 116).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_116).1).1
theorem swF1_10_116 : ∀ c ∈ ((chunk10.certs.drop 116).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_116).1).2
theorem swF1R_10_116 : ∀ c ∈ ((chunk10.certs.drop 116).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_116).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
