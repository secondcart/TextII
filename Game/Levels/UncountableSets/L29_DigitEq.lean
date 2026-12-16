import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 29
Title "数学的帰納法で全成分の一致を得る"

Introduction "
「任意の二列について、符号が等しければ n 番目の値が等しい」を n に関する命題とします。`revert n` で n を戻し、`apply TextII.natInduction` で基底と帰納段階に分けましょう。二列を先に固定しないのは、尾部にも帰納法の仮定を使うためです。
"

/-- 数学的帰納法で全成分の一致を得る。 -/
Statement (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  Hint (strict := true) "帰納する変数 {n} をゴールに戻し、「すべての自然数について」という形にします。"
  Hint (hidden := true) (strict := true) "入力例　`revert {n}`"
  revert n
  Hint (strict := true) "基底と帰納段階に分けます。帰納する変数以外の量化はそのまま残します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint (strict := true) "最初は添字が 0 の場合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.headEq`"
  exact TextII.headEq
  Hint (strict := true) "任意の k で、k の場合から k + 1 の場合を導く補題を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.digitEqStep`"
  exact TextII.digitEqStep

NewTheorem TextII.digitEqStep

Conclusion "
### 紙の証明
第 0 成分は、符号が左右どちらの区間に入るかで決まる。符号が等しい二列から共通の先頭を除くと、尾部の符号も等しい。尾部に帰納法の仮定を使えば、その第 n 成分、すなわち元の第 n+1 成分が等しい。
"
