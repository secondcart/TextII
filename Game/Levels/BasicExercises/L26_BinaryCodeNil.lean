import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 26
Title "有限列の符号化：帰納法の基底段階"

Introduction "
有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

比較対象を任意にしておくことが帰納法で重要です。
"

/-- 有限列の符号化：帰納法の基底段階。 -/
Statement : ∀ r : List Bool, TextII.binaryCode [] = TextII.binaryCode r → ([] : List Bool) = r := by
  Hint (strict := true) "比較する任意の列と符号の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro r h`"
  intro r h
  Hint (strict := true) "比較する列が空かどうかを分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {r} with _ | ⟨b, {r}⟩`"
  rcases r with _ | ⟨b, r⟩
  Hint (strict := true) "空列同士なら等しいです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl
  Hint (strict := true) "空でない列の符号は正です。途中で使う `0 < TextII.binaryCode ({b} :: {r})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp := TextII.binaryCodeConsPos {b} {r}`"
  have hp := TextII.binaryCodeConsPos b r
  Hint (strict := true) "空列の符号を0に展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 0 = TextII.binaryCode ({b} :: {r}) at {h}`"
  change 0 = TextII.binaryCode (b :: r) at h
  Hint (strict := true) "正の符号と0は等しくなりません。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.binaryCodeConsEq

Conclusion "
### 証明を振り返る
空列と同じ符号を持つなら符号は 0 です。空でない列の符号は正なので、相手も空列に限られます。
"
