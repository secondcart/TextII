import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 27
Title "有限列の符号化：帰納段階"

Introduction "
有限列を長さごとに分類する方法と、空列に 0 を割り当てて一文字ずつ符号化する方法を比べます。空列と先頭がある列を区別しましょう。

帰納法の仮定は任意の比較対象 r に使える形です。二つの列の残りが一致することを示します。
"

/-- 有限列の符号化：帰納段階。 -/
Statement (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  Hint (strict := true) "任意の比較対象と符号の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro r h`"
  intro r h
  Hint (strict := true) "比較対象が空かどうかを分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {r} with _ | ⟨c, {r}⟩`"
  rcases r with _ | ⟨c, r⟩
  Hint (strict := true) "空でない列の符号が正であることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hp := TextII.binaryCodeConsPos {b} {l}`"
  have hp := TextII.binaryCodeConsPos b l
  Hint (strict := true) "右側の空列の符号を0にします。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change TextII.binaryCode ({b} :: {l}) = 0 at {h}`"
  change TextII.binaryCode (b :: l) = 0 at h
  Hint (strict := true) "整数の等式や不等式をまとめ、両立するかを計算で調べましょう。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "先頭と残りの符号が等しいことを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.binaryCodeConsEq {b} {c} {l} {r} {h} with ⟨hbc, ht⟩`"
  rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩
  Hint (strict := true) "残りの列について帰納法の仮定を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have hl := {ih} {r} {ht}`"
  have hl := ih r ht
  Hint (strict := true) "先頭と残りが一致するので列が等しいです。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hbc}, {hl}]`"
  rw [hbc, hl]

NewTheorem TextII.binaryCodeNil

Conclusion "
### 証明を振り返る
同じ符号から先頭の一致と残りの符号の一致を得ます。残りの列に帰納仮定を使えば、先頭を戻した列全体も一致します。
"
