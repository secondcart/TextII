import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 8
Title "0–1無限列全体は非可算"

Introduction "
列挙 f を表と見ます。第 n 行の第 n 成分が `f n n` です。この位置だけは必ず違うように、新しい列の第 n 成分を決めます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 0–1無限列全体は非可算。 -/
Statement : ¬ Countable TextII.BitSeq := by
  Hint "可算であると仮定します。"
  Hint (hidden := true) "入力例　`intro hc`"
  intro hc
  Hint (strict := true) "全射による列挙を得るため、空でないという証明を型クラスとして登録します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Nonempty TextII.BitSeq := TextII.bitsNonempty`"
  letI : Nonempty TextII.BitSeq := TextII.bitsNonempty
  Branch
    have henum := (TextII.countableIffEnumeration TextII.BitSeq).mp hc
    Hint "{henum} はすべての二値列を列挙できるという主張です。列挙の規則と、その全射性を取り出しましょう。"
    Hint (hidden := true) "入力例　`rcases {henum} with ⟨f, hf⟩`"
    rcases henum with ⟨f, hf⟩
  Hint (strict := true) "第19ワールドの非空集合の可算性と列挙の同値を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.countableIffEnumeration TextII.BitSeq).mp {hc} with ⟨f, hf⟩`"
  rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩
  Hint "どの列挙も全射になれないことに矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.noSurjBitSeq {f} {hf}`"
  exact TextII.noSurjBitSeq f hf

NewTheorem TextII.bitsNonempty TextII.noSurjBitSeq

Conclusion "
### 紙の証明
すべての二値列を列挙できると仮定し、第 n 行の n 番目を反転して新しい列を作る。この列は、どの第 n 行とも n 番目で異なる。列挙に漏れが生じるので仮定に反する。
"
