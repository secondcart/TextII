import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 3
Title "空集合を含む族には選択関数がない"

Introduction "空集合を含む族には選択関数がない。仮定と証明目標を確認しましょう。"

/-- 空集合を含む族には選択関数がない。 -/
Statement {ι α : Type*} (A : ι → Set α) (i : ι) (h : A i = ∅) : ¬ ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint "選択関数が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro he`。変数名は画面に合わせてください。"
  intro he
  Hint "写像 c と選択条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases he with ⟨c, hc⟩`。変数名は画面に合わせてください。"
  rcases he with ⟨c, hc⟩
  Hint (strict := true) "空集合に対応する添字で選択条件を使います。"
  Hint (hidden := true) "入力例：`have hi : c i ∈ A i := hc i`。変数名は画面に合わせてください。"
  have hi : c i ∈ A i := hc i
  Hint "A i を空集合に置き換えます。"
  Hint (hidden := true) "入力例：`rw [h] at hi`。変数名は画面に合わせてください。"
  rw [h] at hi
  Hint "空集合への所属は矛盾です。"
  Hint (hidden := true) "入力例：`exact hi`。変数名は画面に合わせてください。"
  exact hi

NewTheorem TextII.sampleChoiceValid

Conclusion "空集合を含む族には選択関数がないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 選択関数が存在すると仮定します。 Lean：`intro he`\n2. 仮定を分解し、必要な証人や条件を取り出す。 写像 c と選択条件を取り出します。 Lean：`rcases he with ⟨c, hc⟩`\n3. 後で利用する中間結果を証明する。 空集合に対応する添字で選択条件を使います。 Lean：`have hi : c i ∈ A i := hc i`\n4. 等式または同値を用いて書き換える。 A i を空集合に置き換えます。 Lean：`rw [h] at hi`\n5. 得られた証明を現在の結論に適用する。 空集合への所属は矛盾です。 Lean：`exact hi`"
