import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 20
Title "整数から偶数全体への全射性"

Introduction "
整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

終域の元を先に固定します。それに写る入力を具体的にどう選ぶかがポイントです。
"

/-- 整数から偶数全体への全射性。 -/
Statement : Function.Surjective TextII.evenDouble := by
  Hint (strict := true) "任意の偶数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro z`"
  intro z
  Hint (strict := true) "偶数であることの証人を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {z}.property with ⟨n, hn⟩`"
  rcases z.property with ⟨n, hn⟩
  Hint (strict := true) "その整数を原像として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{n}, ?_⟩`"
  refine ⟨n, ?_⟩
  Hint (strict := true) "部分型の等号を値の等号に帰着させます。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "証人の性質の等号を反転します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn}.symm`"
  exact hn.symm

NewTheorem TextII.evenDoubleInj

Conclusion "
### 証明を振り返る
偶数であることの証明には、ある整数 n の 2 倍であるという情報があります。そこから n を取り出せば原像が見つかります。
"
