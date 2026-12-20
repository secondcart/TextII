import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 5
Title "任意の法についての対称性"

Introduction "
二つの整数を入れ替えると、差はどう変わるでしょうか。元の合同から倍率 k と等式を取り出し、逆向きの合同を考えます。

第10回では倍率に掛ける数が定数 2 でした。ここでは `d * k` のように変数どうしの積を扱うので、最後の等式の確認に `nlinarith` を使います。`only [hk]` は、使う仮定を等式 hk に絞る指定です。
"

/-- 任意の法についての対称性。 -/
Statement (d : ℤ) : TextII.RelSymm (TextII.modRel d) := by
  Hint "二つの整数と合同関係を仮定します。"
  Hint (hidden := true) "入力例　`intro m n hmn`"
  intro m n hmn
  Hint "{m}-{n}={d}*k を満たす整数 k を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hmn} with ⟨k, hk⟩`"
  rcases hmn with ⟨k, hk⟩
  Hint "結論の合同関係を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.modRel`"
  unfold TextII.modRel
  Hint "{m} − {n} が {d} の {k} 倍なら、{n} − {m} は {d} の何倍になりますか。"
  Hint (hidden := true) "入力例　`refine ⟨-{k}, ?_⟩`"
  refine ⟨-k, ?_⟩
  Hint "元の等式 {hk} を使って、選んだ倍率で逆向きの等式が成り立つことを確認しましょう。"
  Hint (hidden := true) "入力例　`nlinarith only [{hk}]`"
  nlinarith only [hk]

Conclusion "
### 紙の証明
m − n = dk とします。両辺の符号を反転すれば n − m = d(−k) です。−k も整数なので、同じ法で n と m は合同です。`nlinarith only [hk]` は、選んだ証人でこの等式が成り立つことを確かめています。
"
