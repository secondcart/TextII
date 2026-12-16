import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 26
Title "有限列の符号化：帰納法の基底段階"

Introduction "比較対象を任意にしておくことが帰納法で重要です。"

/-- 有限列の符号化：帰納法の基底段階。 -/
Statement : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  Hint "比較する任意の列と符号の等号を取ります。"
  Hint (hidden := true) "入力例：`intro r h`。変数名は画面に合わせてください。"
  intro r h
  Hint "比較する列が空かどうかを分けます。"
  Hint (hidden := true) "入力例：`rcases r with _ | ⟨b, r⟩`。変数名は画面に合わせてください。"
  rcases r with _ | ⟨b, r⟩
  Hint "空列同士なら等しいです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl
  Hint (strict := true) "空でない列の符号は正です。"
  Hint (hidden := true) "入力例：`have hp := TextII.binaryCodeConsPos b r`。変数名は画面に合わせてください。"
  have hp := TextII.binaryCodeConsPos b r
  Hint "空列の符号を0に展開します。"
  Hint (hidden := true) "入力例：`change 0 = TextII.binaryCode (b :: r) at h`。変数名は画面に合わせてください。"
  change 0 = TextII.binaryCode (b :: r) at h
  Hint "正の符号と0は等しくなりません。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.binaryCodeConsEq

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 比較する任意の列と符号の等号を取ります。 Lean：`intro r h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 比較する列が空かどうかを分けます。 Lean：`rcases r with _ | ⟨b, r⟩`\n3. 両辺が定義上等しいことを確認する。 空列同士なら等しいです。 Lean：`rfl`\n4. 後で利用する中間結果を証明する。 空でない列の符号は正です。 Lean：`have hp := TextII.binaryCodeConsPos b r`\n5. 定義上等しい具体的な式に読み替える。 空列の符号を0に展開します。 Lean：`change 0 = TextII.binaryCode (b :: r) at h`\n6. 整数・自然数の線形算術を確認する。 正の符号と0は等しくなりません。 Lean：`omega`"
