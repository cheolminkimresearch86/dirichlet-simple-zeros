module

public import W10CGLTransferAdapter
public import W8Transfer

public section

namespace W10CGLRaw

/-- Discharge the transfer signature directly with the historical proof. -/
theorem parent_transfer : UnitBandTransfer := @W8Transfer.density

end W10CGLRaw
