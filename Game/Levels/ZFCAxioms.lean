import Game.Levels.ZFCAxioms.L01_Extensional
import Game.Levels.ZFCAxioms.L02_SetExt
import Game.Levels.ZFCAxioms.L03_EmptyUnique
import Game.Levels.ZFCAxioms.L04_PairMembers
import Game.Levels.ZFCAxioms.L05_SingletonExists
import Game.Levels.ZFCAxioms.L06_UnionForward
import Game.Levels.ZFCAxioms.L07_UnionBackward
import Game.Levels.ZFCAxioms.L08_UnionExists
import Game.Levels.ZFCAxioms.L09_SubsetRefl
import Game.Levels.ZFCAxioms.L10_SelfInPower
import Game.Levels.ZFCAxioms.L11_TypedSeparation
import Game.Levels.ZFCAxioms.L12_SeparationSubset
import Game.Levels.ZFCAxioms.L13_SeparationRussell
import Game.Levels.ZFCAxioms.L14_InterExists
import Game.Levels.ZFCAxioms.L15_DiffExists
import Game.Levels.ZFCAxioms.L16_EmptyFromSep
import Game.Levels.ZFCAxioms.L17_IdentityUnique
import Game.Levels.ZFCAxioms.L18_IdentityOn
import Game.Levels.ZFCAxioms.L19_IdentityReplacement
import Game.Levels.ZFCAxioms.L20_TypedImage
import Game.Levels.ZFCAxioms.L21_SuccessorMem
import Game.Levels.ZFCAxioms.L22_InfinityEmpty
import Game.Levels.ZFCAxioms.L23_InfinitySuccessor
import Game.Levels.ZFCAxioms.L24_EmptyViaInfinitySep
import Game.Levels.ZFCAxioms.L25_EmptyExistsUnique
import Game.Levels.ZFCAxioms.L26_FoundationWitness
import Game.Levels.ZFCAxioms.L27_NoSelfMembership
import Game.Levels.ZFCAxioms.L28_NoTwoCycle
import Game.Levels.ZFCAxioms.L29_NoCycleExists
import Game.Levels.ZFCAxioms.L30_FoundationNoInternalPred
import Game.Levels.ZFCAxioms.L31_DescendingRangePred
import Game.Levels.ZFCAxioms.L32_NoDescending
import Game.Levels.ZFCAxioms.L33_ChooseOne
import Game.Levels.ZFCAxioms.L34_ChooseAll
import Game.Levels.ZFCAxioms.L35_ExplicitChoice

World "ZFCAxioms"
Title "第23回　ZFCの公理を眺める"
Introduction "
第22回では、好きな条件で対象をすべて集めると矛盾が生じました。では、どんな集合なら存在を認めてよいのでしょうか。

`E x A` を「`x` は `A` の元」と読んで、使う公理を一つずつ仮定に置きます。たとえば「空の集合が二つあれば一致する」と「空の集合がある」を、別々に証明します。

`Set α` で同じ操作をしたときに何が変わるかにも注目しましょう。ZFC の公理の役割をたどるための演習です。Lean の中に ZFC のモデル全体を構成することまでは扱いません。
"
Conclusion "
### 存在と一意性

外延性があれば、同じ所属条件を満たす対象は一致します。対・和集合・冪集合の公理は、それぞれの所属条件を満たす対象の存在を保証します。分出はすでにある集合の元を条件で絞り、置換は各入力にただ一つ定まる値を集めます。

### 空集合と後者

今回の無限公理は、空集合を含み後者を取る操作で閉じた集合の存在を保証します。第22問ではそこから空集合を取り出し、第24問では分出の範囲だけを取りました。どちらの方法でも、空の対象の一意性を保証するのは外延性です。

### 型と所属

`Set α` では元の型が決まっており、分出や像を所属条件で直接定義できます。任意の関係 `E` に対しては、その条件を表す対象があるという仮定が必要です。分出と置換では、一階の公理図式の考え方を特定の述語や関係について調べました。

### 正則性と降下列

空でない集合には、その集合と共通の元を持たない元があります。対の公理と合わせると、自己所属も二つの対象の間の所属循環も起こりません。第32問では列の値全体が集合になると仮定し、所属をどこまでも下り続ける列も排除しました。

### 選択の出番

第33・34問の模範解答は `Classical.choice` を使いました。第33問は非空性の証明を一度分解する方法でも示せます。第34問は型ごとの非空性から同時に値を選び、第35問はすべての添字に共通の規則を式で与えました。

選び方をさらに調べるなら、第19回から分かれる[第24回「選択公理」](../choiceaxiom) へ進めます。後者を繰り返して数を作る過程は、この回に続く[第25回「自然数を集合から作る」](../naturalconstruction) で学びます。
"
