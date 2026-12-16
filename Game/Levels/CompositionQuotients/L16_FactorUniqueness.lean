import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 16
Title "商集合を通る写像の一意性"

Introduction "
商型への射影は元を同値類に送ります。商型から写像を作るには、同じ類のどの代表元で計算しても値が等しい必要があります。

別の候補 H が同じ合成を満たすと仮定します。商写像の全射性がすべての値を決めます。
"

/-- 商集合を通る写像の一意性。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  Hint (strict := true) "任意の商型の元 q における値を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`funext q`"
  funext q
  Hint (strict := true) "商写像の全射性を利用して代表元を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.projectionSurjective {s} {q} with ⟨a, ha⟩`"
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  Hint (strict := true) "{q} を射影された {a} に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {ha}]`"
  rw [← ha]
  Hint (strict := true) "写像の等号に入力 {a} を適用します。途中で使う `{f} {a} = {H} (TextII.projection {s} {a})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hv : {f} {a} = {H} (TextII.projection {s} {a}) := congrArg (fun k : {α} → {β} => k {a}) {hH}`"
  have hv : f a = H (TextII.projection s a) := congrArg (fun k : α → β => k a) hH
  Hint (strict := true) "等号の向きを逆にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hv}.symm`"
  exact hv.symm

NewTheorem TextII.factorExist

Conclusion "
### 紙の証明
任意の商型の元はある a の同値類です。条件を満たす写像は、この元で必ず f(a) という値を取ります。したがって二つの候補はどの元でも同じ値を取り、一致します。
"
