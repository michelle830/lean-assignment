variables (A : Type) (PP QQ : A → Prop)

theorem dm_pred : (∀ x : A, (¬ PP x ∧ ¬ QQ x)) → ¬ (∃ x : A, (PP x ∨ QQ x)) :=
begin
  assume h,
  assume ex,
  cases ex with a ha,
  cases h a with hnp hnq,
  cases ha with hp hq,
  apply hnp,
  exact hp,
  apply hnq,
  exact hq,
end
