import Game.Levels.CardinalityBijections.L01_SameSizeDef
import Game.Levels.CardinalityBijections.L02_SameSizeIffBijective
import Game.Levels.CardinalityBijections.L03_SameSizeRefl
import Game.Levels.CardinalityBijections.L04_SameSizeSymm
import Game.Levels.CardinalityBijections.L05_SameSizeTrans
import Game.Levels.CardinalityBijections.L06_CardEqToSize
import Game.Levels.CardinalityBijections.L07_SameSizeIffCardEq
import Game.Levels.CardinalityBijections.L08_Embedding
import Game.Levels.CardinalityBijections.L09_SuccEmbedding
import Game.Levels.CardinalityBijections.L10_StageZero
import Game.Levels.CardinalityBijections.L11_StageSucc
import Game.Levels.CardinalityBijections.L12_StarMem
import Game.Levels.CardinalityBijections.L13_StarClosed
import Game.Levels.CardinalityBijections.L14_OutsideRange
import Game.Levels.CardinalityBijections.L15_Inside
import Game.Levels.CardinalityBijections.L16_Outside
import Game.Levels.CardinalityBijections.L17_InsideInside
import Game.Levels.CardinalityBijections.L18_OutsideOutside
import Game.Levels.CardinalityBijections.L19_Mixed
import Game.Levels.CardinalityBijections.L20_SbInjective
import Game.Levels.CardinalityBijections.L21_StepBackSucc
import Game.Levels.CardinalityBijections.L22_StepBack
import Game.Levels.CardinalityBijections.L23_SurjInside
import Game.Levels.CardinalityBijections.L24_SurjOutside
import Game.Levels.CardinalityBijections.L25_SbSurjective
import Game.Levels.CardinalityBijections.L26_SchroederBernstein
import Game.Levels.CardinalityBijections.L27_SuccStageZero
import Game.Levels.CardinalityBijections.L28_SuccStageStep
import Game.Levels.CardinalityBijections.L29_SuccStage
import Game.Levels.CardinalityBijections.L30_SuccStar
import Game.Levels.CardinalityBijections.L31_SuccOddOutside
import Game.Levels.CardinalityBijections.L32_SuccPair
import Game.Levels.CardinalityBijections.L33_HalfToClosed
import Game.Levels.CardinalityBijections.L34_HalfBounds
import Game.Levels.CardinalityBijections.L35_ClosedToHalf
import Game.Levels.CardinalityBijections.L36_IntervalSameSize
import Game.Levels.CardinalityBijections.L37_SizeLERefl
import Game.Levels.CardinalityBijections.L38_SizeLETrans
import Game.Levels.CardinalityBijections.L39_SizeLEAntisymm
import Game.Levels.CardinalityBijections.L40_SameSizeToLE
import Game.Levels.CardinalityBijections.L41_SizeIffMutual
import Game.Levels.CardinalityBijections.L42_FinInclude
import Game.Levels.CardinalityBijections.L43_CardLEToSize
import Game.Levels.CardinalityBijections.L44_SizeLEIffCardLE
import Game.Levels.CardinalityBijections.L45_SizeLTIffCardLT
import Game.Levels.CardinalityBijections.L46_PosToInt
import Game.Levels.CardinalityBijections.L47_IntCodePos
import Game.Levels.CardinalityBijections.L48_IntCodeInj
import Game.Levels.CardinalityBijections.L49_IntCodeCast
import Game.Levels.CardinalityBijections.L50_IntCodeNatPos
import Game.Levels.CardinalityBijections.L51_IntToPosCast
import Game.Levels.CardinalityBijections.L52_IntToPosInj
import Game.Levels.CardinalityBijections.L53_PosNatSameSizeInt

World "CardinalityBijections"
Title "第18回　濃度と全単射"
Introduction "
半開区間 `[0, 1)` に右端の 1 を加えると、点の数は増えるでしょうか。元を一つずつ数えられないときにも、二つの集合の大きさを比べる方法があります。

第17回では有限集合の元を番号に対応させました。今回は、二つの型の間に全単射が存在することを「濃度が等しい」と呼びます。片方向ずつ単射を作れたとき、そこから全単射をどう組み立てられるかが中心の問いです。

第10〜26問で Schröder–Bernstein の定理を証明し、後続写像と区間で構成を試します。最後に正の自然数と整数を比べます。第26・36・53問には紙の課題もあります。
"
Conclusion "
### 二方向の単射から全単射を作る
`f : α → β` と `g : β → α` が単射だとします。g の像から漏れた点を A₀ に集め、一往復するたびに次の段階を作ります。その和集合 `A*` の内側では f で進み、外側では g の原像に戻るのが `TextII.sbMap f g` です。

### 内側と外側で値が重ならない理由
内側から一往復しても `A*` の中にいます。内側と外側で出力が一致すれば、g で戻した点が内側と外側に同時に属し、閉性に反します。全射性の証明では、出力 b に対して `g b` が内側なら一段戻り、外側ならその点を入力にできます。

### 後続写像と区間
両方に後続写像を使うと、`A*` は偶数全体になり、全単射は 0 と 1、2 と 3、… を交換します。冒頭の区間では包含と半分にする写像が単射なので、右端を加えても濃度は同じです。紙の課題では、右端を空けるためにどの点を動かすかも調べました。

### 有限型と無限集合の比較
有限型では、濃度の一致・大小・狭義の大小は、要素数の `=`・`≤`・`<` とそれぞれ一致します。正の自然数と整数の比較では、包含と整数の符号化を使い、両方向に単射を作って同じ濃度だと示しました。

### 排中律と古典的選択
第14問の `by_contra` と第20・25問の `by_cases` で排中律を使います。`TextII.sbMap` も `A*` への所属を古典論理で判定し、外側では `Classical.choose` で原像を選びます。第16問でその性質を確かめました。第2・36・39問の `Equiv.ofBijective` や第6・43問の `Fintype.equivFin` も古典的選択を使います。これは Lean での今回の構成が依存する公理です。Schröder–Bernstein の定理は、古典的な集合論では選択公理を仮定せずに証明できます。

次に学べるのは第19回「可算集合」と第21回「Cantor の定理」です。
"
