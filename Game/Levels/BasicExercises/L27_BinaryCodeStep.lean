import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 27
Title "有限列の符号化：帰納段階"

Introduction "帰納法の仮定は任意の比較対象 r に使える形です。二つの列の残りが一致することを示します。"

/-- 有限列の符号化：帰納段階。 -/
Statement (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  Hint "任意の比較対象と符号の等号を取ります。"
  Hint (hidden := true) "入力例：`intro r h`。変数名は画面に合わせてください。"
  intro r h
  Hint "比較対象が空かどうかを分けます。"
  Hint (hidden := true) "入力例：`rcases r with _ | ⟨c, r⟩`。変数名は画面に合わせてください。"
  rcases r with _ | ⟨c, r⟩
  Hint (strict := true) "空でない列の符号が正であることを使います。"
  Hint (hidden := true) "入力例：`have hp := TextII.binaryCodeConsPos b l`。変数名は画面に合わせてください。"
  have hp := TextII.binaryCodeConsPos b l
  Hint "右側の空列の符号を0にします。"
  Hint (hidden := true) "入力例：`change TextII.binaryCode (b :: l) = 0 at h`。変数名は画面に合わせてください。"
  change TextII.binaryCode (b :: l) = 0 at h
  Hint "矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "先頭と残りの符号が等しいことを取り出します。"
  Hint (hidden := true) "入力例：`rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩`。変数名は画面に合わせてください。"
  rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩
  Hint (strict := true) "残りの列について帰納法の仮定を適用します。"
  Hint (hidden := true) "入力例：`have hl := ih r ht`。変数名は画面に合わせてください。"
  have hl := ih r ht
  Hint "先頭と残りが一致するので列が等しいです。"
  Hint (hidden := true) "入力例：`rw [hbc, hl]`。変数名は画面に合わせてください。"
  rw [hbc, hl]

NewTheorem TextII.binaryCodeNil

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の比較対象と符号の等号を取ります。 Lean：`intro r h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 比較対象が空かどうかを分けます。 Lean：`rcases r with _ | ⟨c, r⟩`\n3. 後で利用する中間結果を証明する。 空でない列の符号が正であることを使います。 Lean：`have hp := TextII.binaryCodeConsPos b l`\n4. 定義上等しい具体的な式に読み替える。 右側の空列の符号を0にします。 Lean：`change TextII.binaryCode (b :: l) = 0 at h`\n5. 整数・自然数の線形算術を確認する。 矛盾します。 Lean：`omega`\n6. 仮定を分解し、必要な証人や条件を取り出す。 先頭と残りの符号が等しいことを取り出します。 Lean：`rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩`\n7. 後で利用する中間結果を証明する。 残りの列について帰納法の仮定を適用します。 Lean：`have hl := ih r ht`\n8. 等式または同値を用いて書き換える。 先頭と残りが一致するので列が等しいです。 Lean：`rw [hbc, hl]`"
