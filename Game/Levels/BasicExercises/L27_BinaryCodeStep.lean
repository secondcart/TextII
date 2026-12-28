import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 27
Title "有限列の符号化：帰納段階"

Introduction "
左の列が `b :: l` のとき、右の列からも先頭を外すと、比較相手が変わります。第26問で `∀ r` を性質に含めたことが、どの時点で役に立つでしょうか。
"

/-- 有限列の符号化：帰納段階。 -/
Statement (b : Bool) (l : List Bool) (ih : ∀ r : List Bool, TextII.binaryCode l = TextII.binaryCode r → l = r) : ∀ r : List Bool, TextII.binaryCode (b :: l) = TextII.binaryCode r → b :: l = r := by
  Hint "新しい比較相手と符号の等号を受け取ります。"
  Hint (hidden := true) "入力例　`intro r h`"
  intro r h
  Hint "右の列が空か、先頭を持つかで分けます。"
  Hint (hidden := true) "入力例　`rcases {r} with _ | ⟨c, {r}⟩`"
  rcases r with _ | ⟨c, r⟩
  Hint (strict := true) "空の場合、左の符号について第24問の不等式を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hp := TextII.binaryCodeConsPos {b} {l}`"
  have hp := TextII.binaryCodeConsPos b l
  Hint "仮定の右辺を空列の符号に直します。"
  Hint (hidden := true) "入力例　`change TextII.binaryCode ({b} :: {l}) = 0 at {h}`"
  change TextII.binaryCode (b :: l) = 0 at h
  Hint "正の符号と 0 が一致する矛盾を示します。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint (strict := true) "両方に先頭があるので、第25問から先頭の等号と残りの符号の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.binaryCodeConsEq {b} {c} {l} {r} {h} with ⟨hbc, ht⟩`"
  rcases TextII.binaryCodeConsEq b c l r h with ⟨hbc, ht⟩
  Hint (strict := true) "右の列の残りを新たな比較相手として、帰納法の仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`have hl := {ih} {r} {ht}`"
  have hl := ih r ht
  Hint "先頭と残りの列の等号で書き換え、列全体の一致を示します。"
  Hint (hidden := true) "入力例　`rw [{hbc}, {hl}]`"
  rw [hbc, hl]

NewTheorem TextII.binaryCodeNil

Conclusion "
### 証明を振り返る
右が空なら符号の正値性に反します。右が `c :: r` なら、第25問により `b = c` で、`l` と `r` の符号も一致します。帰納法の仮定は任意の比較相手に使えるので、`c :: r` から先頭を外した `r` にも適用でき、`l = r` が得られます。
"
