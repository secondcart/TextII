import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 8
Title "二値列全体は非可算"

Introduction "
第7問が否定したのは自然数からの全射です。自然数への単射で定義した「可算」と、どうつながるでしょうか。

第3問でそろえた非空条件と、第19回の列挙による特徴付けを組み合わせます。
"

/-- 二値列全体は非可算。 -/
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
  Hint (strict := true) "第19回第36問の同値のうち、可算性から列挙を得る向きを使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.countableIffEnumeration TextII.BitSeq).mp {hc} with ⟨f, hf⟩`"
  rcases (TextII.countableIffEnumeration TextII.BitSeq).mp hc with ⟨f, hf⟩
  Hint "どの列挙も全射になれないことに矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.noSurjBitSeq {f} {hf}`"
  exact TextII.noSurjBitSeq f hf

NewTheorem TextII.bitsNonempty TextII.noSurjBitSeq

Conclusion "
### 紙の証明
二値列全体が可算だとします。空ではないので、自然数から二値列全体への全射が存在します。これは第7問と矛盾するため、二値列全体は非可算です。

列挙の存在を得る `TextII.countableIffEnumeration` は、番号に対応する元があるかを古典論理で判定し、存在すれば選び出す構成を使います。反転だけで列挙の漏れを示した第7問と、ここが異なります。

### 紙で考える課題
四本の二値列の最初の四成分が、上から順に `0000`、`1111`、`0101`、`1010` です。行も位置も 0 から数えます。対角成分を反転した列の先頭四成分を書き、どの行とも違うことを確かめてください。

次に、ある位置から先がすべて 0 になる列だけを考えます。これらの列はなぜ可算ですか。すべてを並べた表で同じ反転をしても矛盾しない理由を説明しましょう。
"
