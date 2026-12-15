import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 3
Title "空集合を含む族には選択関数がない"

Introduction "空集合を含む族には選択関数がない。仮定と証明目標を確認しましょう。"

/-- 空集合を含む族には選択関数がない。 -/
Statement {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint "選択関数が存在すると仮定します。"
  intro he
  Hint "写像 c と選択条件を取り出します。"
  rcases he with ⟨c, hc⟩
  Hint "空集合に対応する添字で選択条件を使います。"
  have hi : c i ∈ A i := hc i
  Hint "A i を空集合に置き換えます。"
  rw [h] at hi
  Hint "空集合への所属は矛盾です。"
  exact hi

NewTheorem TextII.sampleChoiceValid

Conclusion "空集合を含む族には選択関数がないを証明できました。"
